import UMP.UnitTriGrid

/-! # Reading a pending panel as a closed scalar program

Rows and columns here are physical slots. The same input arrays feed
both halves of the pending correction. The right array carries its own
height even if the panel has no rows.
-/
namespace UMP.Root.UnitStep.Stack.Buffer.Physical
open UnitCost Gather Rect.Scalar.Tile
variable {F : Type} [Field F] [DecidableEq F] {r n a c : ℕ}

abbrev Data (F : Type) := Gather.Grid F × Gather.Grid F × Gather.Grid F
abbrev Query (F : Type) := Data F × ℕ × ℕ

/-- Mathematical representation of the panel arrays. -/
def encode (s : Buffer (Fin a) (Fin c) F) : Data F :=
  (toRows (Matrix.of fun x v => s.base v x),toRows (left s.tail),toRows (right s.tail))

def step : Code F ((Query F × ℕ) × F) F :=
  let z : Code F ((Query F × ℕ) × F) (Query F) := .pipe .fst .fst
  let t : Code F ((Query F × ℕ) × F) ℕ := .pipe .fst .snd
  let d := Code.pipe (.pipe z .fst) .snd
  let xy := Code.pipe z .snd
  let l := Code.pipe (.both (.pipe d .fst) (.both (.pipe xy .fst) t)) Gather.cell
  let u := Code.pipe (.both (.pipe d .snd) (.both t (.pipe xy .snd))) Gather.cell
  .pipe (.both .snd (.pipe (.both l u) .mul)) .sub

def lookup : Code F (Query F) F :=
  .fold (.pipe (.pipe (.pipe .fst .snd) .snd) .size)
    (.pipe (.both (.pipe .fst .fst) .snd) Gather.cell) step

variable (A : PairMatrix F r n)

theorem cell_run (x : Gather.Grid F) (i j : ℕ) :
    Gather.cell.run A (x,i,j) = ((arrayCell x i j).1,21) := by
  simp [Gather.cell,Code.run,build,arrayCell]

private theorem step_run (b l u : Gather.Grid F) (x v t : ℕ) (z : F) :
    step.run A ((((b,l,u),x,v),t),z) =
      (z-(arrayCell l x t).1*(arrayCell u t v).1,93) := by
  simp [step,Code.run,cell_run]

theorem lookup_eq (b l u : Gather.Grid F) (x v : ℕ) :
    lookup.run A ((b,l,u),x,v) =
      ((arrayCell b x v).1 - ∑ t ∈ Finset.range u.size,
        (arrayCell l x t).1*(arrayCell u t v).1,36+95*u.size) := by
  let f := fun t => (arrayCell l x t).1*(arrayCell u t v).1
  have aux (is : List ℕ) (z : F) :
      iterate (fun i w => step.run A ((((b,l,u),x,v),i),w)) is z =
        (z-(is.map f).sum, 1+95*is.length) := by
    induction is generalizing z with
    | nil => simp [iterate]
    | cons t is ih =>
      rw [iterate,step_run,ih,List.map_cons,List.sum_cons,List.length_cons]
      exact Prod.ext (sub_sub _ _ _) (by dsimp; omega)
  simp only [lookup,Code.run,cell_run,aux,List.length_range,
    ← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  exact Prod.ext rfl (by dsimp; omega)

theorem lookup_spec (s : Buffer (Fin a) (Fin c) F) (x : Fin a) (v : Fin c) :
    lookup.run A (encode s,x.val,v.val) = (s.read v x,36+95*s.tail.length) := by
  have len : (toRows (right s.tail)).size = s.tail.length := by simp [toRows]
  rw [encode,lookup_eq,cell_rows,len,← Fin.sum_univ_eq_sum_range,
    read,← correction_eq,Matrix.mul_apply]
  simp only [Matrix.of_apply,cell_rows]

end UMP.Root.UnitStep.Stack.Buffer.Physical
