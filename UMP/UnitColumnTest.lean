import UMP.UnitColumnRows
import UMP.UnitArrayPick

/-! # Each seed or recovery test uses at most four guarded loads -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)

open Shell.TreeBasis
variable {col : Fin v → UnitColumn F} {a : Vector (Column F) v}
    (D : Fin v → List ℕ) {i : Fin v} {k : Option (Fin v × ℕ)}


def determinant (h : ℕ) (a : Vector (Column F) v) (i j : Fin v) (y w : ℕ) :=
  let u := coeff A h a i y
  let z := coeff A h a j w
  let x := coeff A h a i w
  let r := coeff A h a j y
  let s := Code.mul.run A (u.1,z.1)
  let t := Code.mul.run A (x.1,r.1)
  let d := Code.sub.run A (s.1,t.1)
  (d.1,u.2+z.2+x.2+r.2+s.2+t.2+d.2+12)

def query (h : ℕ) (a : Vector (Column F) v) (i : Fin v) (k : Option (Fin v × ℕ)) (y : ℕ) :=
  let x := match k with
    | none => coeff A h a i y
    | some (j,w) => determinant A h a i j y w
  let f := Code.isZero.run A x.1
  let t := Code.flip.run A f.1
  (t.1,x.2+f.2+t.2+6)

theorem query_eq (p : Ready h col a) (i : Fin v) (k : Option (Fin v × ℕ)) (y : ℕ) :
    (query A h a i k y).1 = decide (request (valAt col) i k y ≠ 0) ∧
    (query A h a i k y).2 ≤ 139 := by
  have x := coeff_eq A p i y
  cases k with
  | none =>
    simp only [query,Code.run,request,x.1,ne_eq]
    exact ⟨by rw [Bool.eq_iff_iff]; simp; exact decide_eq_true_iff.symm,by omega⟩
  | some z =>
    obtain ⟨j,w⟩ := z
    have b := coeff_eq A p j w
    have c := coeff_eq A p i w
    have d := coeff_eq A p j y
    simp only [query,determinant,Code.run,request,Restore.minor,x.1,b.1,c.1,d.1,
      ne_eq]
    exact ⟨by rw [Bool.eq_iff_iff]; simp; exact decide_eq_true_iff.symm,by omega⟩

end UMP.UnitCost.Columns
