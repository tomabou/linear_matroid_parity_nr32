import UMP.UnitColumnAsk

/-! # Reverse recovery pays for the failing request as well -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)

open Shell.TreeBasis
variable {col : Fin v → UnitColumn F} {a : Vector (Column F) v}
    (D : Fin v → List ℕ) {i : Fin v} {k : Option (Fin v × ℕ)}


def replay (h : ℕ) (a : Vector (Column F) v) :
    List (Fin v × Fin v) → Option (List (Pick (Fin v) ℕ)) × ℕ
  | [] => (some [],2)
  | (i,j)::s =>
    let z := replay h a s
    match z.1 with
    | none => (none,z.2+4)
    | some m =>
      let q := ask A D h a i (key j m)
      (q.1.map (fun w => ⟨i,j,w⟩::m),z.2+30+q.2)

theorem replay_eq (p : Ready h col a) (es : List (Fin v × Fin v)) :
    (replay A D h a es).1 = (Sparse.recover (valAt col) D es).1 ∧
    (replay A D h a es).2 ≤ 2+50*es.length+180*(Sparse.recover (valAt col) D es).2 := by
  induction es with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x l ih =>
    rcases x with ⟨i,j⟩
    rw [replay,Sparse.recover,ih.1,List.length_cons]
    cases (Sparse.recover (valAt col) D l).1 with
    | none => exact ⟨rfl,by dsimp only; omega⟩
    | some m =>
      obtain ⟨e,w⟩ := ask_eq A D p i (key j m)
      simp only [e,true_and]
      omega

end UMP.UnitCost.Columns
