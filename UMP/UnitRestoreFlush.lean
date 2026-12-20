import UMP.CostRectPlan
import UMP.CostLongPanels

/-! # Scalar re-materialization of a pivot panel

Use the actual scalar tensor program with the incoming seed, even on
partly filled panels. There is a direct return for an empty panel.
The new matrix retains just the stored grid and the inverse indices.
-/
namespace UMP.UnitRestore
open Panels.Exec Panels.Exec.Buffering Root.UnitStep.Stack Rect.Scalar
variable {I J F : Type} [Field F] {q k : ℕ}
variable (R : Rect.Seed F q k) (hq : 2 ≤ q) (xs : List I) (ys : List J)

/-- Converting the row, column and factor spines to indexed arrays,
including length traversals and copying the factors for each of the two
input grids. The input cells read the physical key, a factor reference,
and its scalar at the inverse index. Each grid also pays for its nested
loop control and stores. -/
def gatherCost (a c b : ℕ) :=
  8 + 8*a+8*c+18*b +
    (2+a*(5+b*(3+1+12+3))) + (2+b*(5+c*(3+1+12+3)))

def ticket (u : Buffer.Ticket I J F) : Built F xs.length ys.length :=
  if ha : 0 < xs.length then
    if hb : 0 < u.width then
      let z := Tile.product R hq ha hb (u.X xs) (u.Y ys)
      ⟨z.grid,2+gatherCost xs.length ys.length u.width+z.steps⟩
    else ⟨0,2⟩
  else ⟨0,1⟩

theorem ticket_spec (u : Buffer.Ticket I J F) (hx : 0 < xs.length) (hb : 0 < u.width) :
    let z := ticket R hq xs ys u
    let t := u.eager xs ys R hq
    z.grid = t.value ∧ z.steps ≤ 2+gatherCost xs.length ys.length u.width+
      (3*t.work+3+5*xs.length) := by
  simp only [ticket,hx,hb,↓reduceDIte,Buffer.Ticket.eager_eq,Buffer.Ticket.execute]
  obtain ⟨e,h⟩ := Tile.product_spec R hq hx hb (u.X xs) (u.Y ys)
  exact ⟨e,Nat.add_le_add_left h _⟩

/-- Per cell load its two labels, read the indexed base, read the
answer, add and store. The two arrays of labels are made once. -/
def mergeCost (a c : ℕ) := 4+8*a+8*c+2+a*(5+c*(6+19+1+1+3))

variable (ix : I → ℕ) (iy : J → ℕ)

def flush (M : Matrix I J F) (ts : List (Term I J F)) : Matrix I J F × ℕ :=
  if ts.isEmpty then (M,1)
  else
    let u : Buffer.Ticket I J F := ⟨fun j i => M i j,ts⟩
    let d := ticket R hq xs ys u
    let rows := xs.toArray
    let cols := ys.toArray
    let cells : UnitBatch.Dense.Grid F xs.length ys.length := UnitBatch.Dense.grid fun i j =>
      M (rows[i.val]'(by simp [rows])) (cols[j.val]'(by simp [cols])) + d.grid i j
    (Matrix.of (fun i j =>
      if hi : ix i < xs.length then
        if hj : iy j < ys.length then UnitBatch.Dense.mat cells ⟨_,hi⟩ ⟨_,hj⟩
        else 0
      else 0),1+d.steps+mergeCost xs.length ys.length)

private theorem overhead {a c b w d : ℕ} (hx : 0 < a) (ht : a ≤ c) (hb : b ≤ a)
    (h : d ≤ 2+gatherCost a c b+(3*w+3+5*a)) :
    1+d+mergeCost a c ≤ 256*(a*c)+3*w := by
  have h1 := Nat.le_mul_of_pos_right a (hx.trans_le ht)
  have h2 := Nat.le_mul_of_pos_left c hx
  have h3 := Nat.mul_le_mul_left a (hb.trans ht)
  have h4 := Nat.mul_le_mul_right c hb
  unfold mergeCost
  unfold gatherCost at h
  linarith only [h,hx,hb,h1,h2,h3,h4]

theorem flush_spec (M : Matrix I J F) (ts : List (Term I J F))
    (hx : 0 < xs.length) (ht : xs.length ≤ ys.length) (hs : ts.length ≤ xs.length) :
    let z := flush R hq xs ys ix iy M ts
    let t := directFlush R hq xs ys ix iy M ts
    z.1 = t.1 ∧ z.2 ≤ 256*(xs.length*ys.length)+3*t.2 := by
  cases ts with
  | nil =>
    refine ⟨rfl,?_⟩
    change 1 ≤ 256*(xs.length*ys.length)+3*0
    have hy := hx.trans_le ht
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | cons f ts =>
    let u : Buffer.Ticket I J F := ⟨fun j i => M i j,f::ts⟩
    obtain ⟨e,h⟩ := ticket_spec R hq xs ys u hx (Nat.succ_pos _)
    unfold u at e h
    simp only [flush,directFlush,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,e]
    exact ⟨trivial,overhead hx ht hs h⟩

end UMP.UnitRestore
