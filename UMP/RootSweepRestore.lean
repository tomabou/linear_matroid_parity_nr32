import UMP.RootSweepPrice
import UMP.PanelsExecBatch

/-!
# Materializing one dictionary restoration panel

The same fixed seed as for the root sweep applies to the pending
rank-one terms. The recorded work is the tiled product's own charge.
Packing, retrieval and the construction of terms are separate operations.
-/

namespace UMP.Panels.Exec
open Root.UnitStep.Stack

variable {I J F : Type} [Field F] [DecidableEq I] [DecidableEq J]
    {q h : ℕ} (seed : Rect.Seed F q h) (hq : 2 ≤ q) (xs : List I) (ys : List J)

private def flushTicket (M : Matrix I J F) (ts : List (Term I J F)) :
    Buffer.Ticket I J F := ⟨fun j i => M i j,ts⟩

/-- The empty list is a no-op. Otherwise tabulate the sum once and
keep the work counter of that very product. -/
def rectFlush (M : Matrix I J F) (ts : List (Term I J F)) : Matrix I J F × ℕ :=
  if ts.isEmpty then (M,0)
  else
    let D := (flushTicket M ts).eager xs ys seed hq
    let rows := xs.toArray
    let cols := ys.toArray
    let cells : UnitBatch.Dense.Grid F xs.length ys.length := UnitBatch.Dense.grid fun i j =>
      M (rows[i.val]'(by simp [rows])) (cols[j.val]'(by simp [cols])) + D.value i j
    (Matrix.of (fun i j =>
      if hi : xs.idxOf i < xs.length then
        if hj : ys.idxOf j < ys.length then UnitBatch.Dense.mat cells ⟨_,hi⟩ ⟨_,hj⟩
        else 0
      else 0),D.work)

theorem rectFlush_nil (M : Matrix I J F) : rectFlush seed hq xs ys M [] = (M,0) := rfl

theorem rectFlush_eq (hx : ∀ i, i ∈ xs) (hy : ∀ j, j ∈ ys)
    (M : Matrix I J F) (ts : List (Term I J F)) :
    (rectFlush seed hq xs ys M ts).1 = flush M ts := by
  cases ts with
  | nil => simp [rectFlush_nil]
  | cons t ts =>
    have hw : 0 < (flushTicket M (t :: ts)).width := Nat.succ_pos ts.length
    ext i j
    simp [rectFlush,Buffer.Ticket.eager_eq,List.idxOf_lt_length_of_mem (hx i),
      List.idxOf_lt_length_of_mem (hy j),UnitBatch.Dense.mat,UnitBatch.Dense.grid,
      Buffer.Ticket.value xs ys _ seed hq hw]
    rfl

variable {C δ : ℝ} {r n : ℕ}

/-- If the inner width squared fits in 4r, neither outer dimension
needs to be charged above a constant times its actual length. -/
theorem rectFlush_work (rate : Rate seed hq C δ) (pos : 0 < C)
    (M : Matrix I J F) (ts : List (Term I J F)) (rows : xs.length = r) (cols : ys.length = n)
    (tall : r ≤ n) (width : ts.length^2 ≤ 4*r) :
    ((rectFlush seed hq xs ys M ts).2 : ℝ) ≤ C * (4*(r:ℝ))^δ * (9*(n:ℝ)*r) := by
  unfold rectFlush
  split
  · simp only [Nat.cast_zero]
    positivity
  · dsimp only
    rw [Buffer.Ticket.eager_eq]
    let u := flushTicket M ts
    have bw : u.width^2 ≤ 4*r := width
    have shape : Cost.shape xs.length ys.length ((u.width:ℝ)^2) ≤ 9*(n:ℝ)*r := by
      rw [rows,cols]
      have x : (u.width:ℝ)^2 ≤ 4*r := by exact_mod_cast bw
      have y : (u.width:ℝ)^2 ≤ 4*n := by
        exact_mod_cast bw.trans (Nat.mul_le_mul_left 4 tall)
      unfold Cost.shape
      nlinarith [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α := ℝ) r)]
    change ((u.execute xs ys seed hq).work : ℝ) ≤ _
    unfold Buffer.Ticket.execute
    split
    · rename_i ha
      split
      · rename_i hb
        have p := rate _ _ _ (4*r) ha hb bw (u.X xs) (u.Y ys)
        push_cast at p
        exact p.trans (mul_le_mul_of_nonneg_left shape (by positivity))
      · simp only [Nat.cast_zero]
        positivity
    · simp only [Nat.cast_zero]
      positivity

end UMP.Panels.Exec
