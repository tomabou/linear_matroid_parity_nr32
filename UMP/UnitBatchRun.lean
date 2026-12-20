import UMP.UnitBatchPack
import UMP.UnitGreedy
import UMP.SweepBuffer

/-!
# One pass with an all-row pending update buffer

Two pending factors are produced from the same pre-pivot table. Both
snapshots are charged at the old pending length, including when the first
push causes a flush. The read counts include rejected input pairs.
-/
namespace UMP.UnitBatch
open UnitPhase UnitPhase.Buffered Dictionary Augment Virtual Finset

variable {F : Type} [Field F] {r n b q k : ℕ}

def updates (B : Table F r n) (u v : Fin r → F) (x y : Fin r) :
    List (Buffer.Factor F r (n*2)) :=
  let a := Vector.ofFn (coeff u v x y)
  [((fun z => (a.get z).1), Buffer.snapshot B x),
   ((fun z => (a.get z).2), Buffer.snapshot B y)]

variable (p : Plan r (n*2) b) (R : Rect.Seed F q k) (hq : 2 ≤ q)
    {B : Table F r n} {W : ℝ} {m : ℕ}

theorem updates_spec (ok : Buffer.Valid B b m W) (hw : Buffer.Budget p R hq W)
    (i : Fin n) (x y : Fin r) :
    let next := Buffer.enqueue p R hq B (updates B (col B i false) (col B i true) x y)
    Buffer.Valid next b (m+2) W ∧ view next = mix (view B) i x y := by
  obtain ⟨hk,he⟩ := ok.enqueue_spec p R hq hw (updates B (col B i false) (col B i true) x y)
  refine ⟨hk, ?_⟩
  ext z j
  rw [view_apply, he]
  simp only [updates, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Matrix.add_apply, Buffer.outer, Matrix.vecMulVec_apply, Rect.vec_get, Buffer.snapshot_eq,
    Matrix.row_apply, mix, Matrix.of_apply, add_assoc]
  simp only [show ∀ d, col B i d = (fun z => view B z (i,d)) from
    fun d => funext (col_eq B i d), view_apply]

structure Report (F : Type) (r n : ℕ) where
  book : Book r n
  buf : Table F r n
  reads : ℕ
  probes : ℕ

def Report.charge (z : Report F r n) (B : Table F r n) (m : ℕ) : Report F r n :=
  {z with reads := z.reads + m, probes := z.probes + Buffer.readOps B.pending * m}

variable [DecidableEq F]

def pass : List (Fin n) → Book r n → Table F r n → Report F r n
  | [], a, B => ⟨a,B,0,0⟩
  | i :: xs, a, B =>
    let u := col B i false
    let v := col B i true
    match seek a u v with
    | none => (pass xs a B).charge B (2*r)
    | some (x,y) =>
      let C := Buffer.enqueue p R hq B (updates B u v x y)
      (pass xs (a.next i x y) C).charge B (2*r + 2*(n*2))

theorem pass_spec {A : PairMatrix F r n} {a : Book r n}
    (ok : Buffer.Valid B b (2*a.history.length) W) (hw : Buffer.Budget p R hq W)
    (good : Correct A (view B) a) (count : a.history.length = a.chosen.card)
    (xs : List (Fin n)) (nd : xs.Nodup) (fresh : ∀ i ∈ xs, i ∉ a.chosen) :
    let z := pass p R hq xs a B
    Greedy A a.chosen xs z.book.chosen ∧
    Correct A (view z.buf) z.book ∧
    Buffer.Valid z.buf b (2*z.book.history.length) W ∧
    z.book.history.length = z.book.chosen.card ∧
    z.reads + 2*(n*2)*a.history.length = 2*r*xs.length + 2*(n*2)*z.book.history.length ∧
    z.probes ≤ 2*b*z.reads := by
  induction xs generalizing a B with
  | nil => exact ⟨.nil _,good,ok,count,by simp [pass],Nat.zero_le _⟩
  | cons i xs ih =>
    have fi := fresh i (by simp)
    have step := good.can_add fi
    have eq : ∀ d, col B i d = (fun z => view B z (i,d)) := fun d => funext (col_eq B i d)
    rw [← eq false, ← eq true] at step
    dsimp only
    rw [pass]
    dsimp only
    cases e : seek a (col B i false) (col B i true) with
    | none =>
      rw [e] at step
      dsimp only at step
      obtain ⟨he,hg,hv,hc,hr,hp⟩ := ih ok good count nd.of_cons
        (fun j hj => fresh j (by simp [hj]))
      refine ⟨.skip (.inr step) he,hg,hv,hc,?_,?_⟩
      · dsimp only [Report.charge]
        rw [List.length_cons]
        nlinarith only [hr]
      · exact (Nat.add_le_add hp (Nat.mul_le_mul_right _ ok.read_bound)).trans
          (by dsimp only [Report.charge]; rw [← mul_add])
    | some pair =>
      rcases pair with ⟨x,y⟩
      rw [e] at step
      dsimp only at step
      obtain ⟨hv,eqv⟩ := updates_spec p R hq ok hw i x y
      have hg := step.2
      rw [← eqv] at hg
      have len : (a.next i x y).history.length = a.history.length + 1 := rfl
      rw [show 2*a.history.length + 2 = 2*(a.next i x y).history.length by rw [len]; ring] at hv
      obtain ⟨he,hok,hv',hc,hr,hp⟩ := ih hv hg
        (by rw [len, Book.chosen_next, card_insert_of_notMem fi,count]) nd.of_cons
        (by
          intro j hj
          rw [Book.chosen_next,mem_insert]
          exact not_or.mpr ⟨fun h => nd.notMem (h ▸ hj), fresh j (by simp [hj])⟩)
      rw [Book.chosen_next] at he
      refine ⟨.take fi step.1 he,hok,hv',hc,?_,?_⟩
      · dsimp only [Report.charge]
        rw [List.length_cons]
        rw [len] at hr
        nlinarith only [hr]
      · exact (Nat.add_le_add hp (Nat.mul_le_mul_right _ ok.read_bound)).trans
          (by dsimp only [Report.charge]; rw [← mul_add])

end UMP.UnitBatch
