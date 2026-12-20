import UMP.UnitColumnTest

/-! # Paying construction and inspection of each candidate pool -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)

open Shell.TreeBasis
variable {col : Fin v → UnitColumn F} {a : Vector (Column F) v}
    (D : Fin v → List ℕ) {i : Fin v} {k : Option (Fin v × ℕ)}


def seekRow (h : ℕ) (a : Vector (Column F) v) (i : Fin v) (k : Option (Fin v × ℕ)) :
    List ℕ → Option ℕ × ℕ
  | [] => (none,2)
  | y::l =>
    let t := query A h a i k y
    if t.1 then (some y,t.2+6)
    else
      let z := seekRow h a i k l
      (z.1,t.2+6+z.2)

def ask (h : ℕ) (a : Vector (Column F) v) (i : Fin v) (k : Option (Fin v × ℕ)) :=
  let u := Sparse.candidates D i k
  let z := seekRow A h a i k u
  (z.1,z.2+18+35*u.length)

theorem seek_eq (p : Ready h col a) (i : Fin v) (k : Option (Fin v × ℕ)) (l : List ℕ) :
    (seekRow A h a i k l).1 =
      (l.find? fun y => decide (request (valAt col) i k y ≠ 0)) ∧
    (seekRow A h a i k l).2 ≤ 2+145*l.length := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons y l ih =>
    obtain ⟨e,w⟩ := query_eq A p i k y
    rw [seekRow,List.find?_cons,e,List.length_cons]
    cases decide (request (valAt col) i k y ≠ 0)
    · exact ⟨ih.1,by simp only [Bool.false_eq_true,ite_false]; omega⟩
    exact ⟨rfl,by simp only [ite_true]; omega⟩

theorem ask_eq (p : Ready h col a) (i : Fin v) (k : Option (Fin v × ℕ)) :
    (ask A D h a i k).1 = Sparse.ask (valAt col) D i k ∧
      (ask A D h a i k).2 ≤ 20+180*(Sparse.candidates D i k).length := by
  obtain ⟨e,w⟩ := seek_eq A p i k (Sparse.candidates D i k)
  exact ⟨e,by dsimp only [ask]; omega⟩

end UMP.UnitCost.Columns
