import UMP.UnitColumnAsk

/-! # Charging the pinned roots on the actual array forest -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)

open Shell.TreeBasis
variable {col : Fin v → UnitColumn F} {a : Vector (Column F) v}
    (D : Fin v → List ℕ) {i : Fin v} {k : Option (Fin v × ℕ)}

open UnitPlanner.ArrayPass

def seed (h : ℕ) (a : Vector (Column F) v) (t : Fin v → Bool) :
    List (Pick (Fin v) ℕ) → Frame (Fin v) ℕ v × ℕ
  | [] => (⟨[],[],Vector.ofFn (fun i => !t i),Vector.ofFn (fun _ => false)⟩,7+10*v)
  | p::l =>
    let r := seed h a t l
    if !r.1.fixed.get p.src && !r.1.fixed.get p.dst then
      let u := ask A D h a p.src (some (p.dst,p.row))
      let z := match u.1 with
        | none => r.1
        | some x => link id r.1 p x
      (z,r.2+40+u.2)
    else (r.1,r.2+12)

theorem seed_eq (p : Ready h col a) (t : Fin v → Bool) (ps : List (Pick (Fin v) ℕ)) :
    (seed A D h a t ps).1 = (plant (valAt col) D t ps).1 ∧
    (seed A D h a t ps).2 ≤ 7+10*v+60*ps.length+180*(plant (valAt col) D t ps).2 := by
  induction ps with
  | nil => exact ⟨rfl,by simp [seed,plant]⟩
  | cons x l ih =>
    rw [seed,plant,ih.1,List.length_cons]
    split
    · obtain ⟨e,w⟩ := ask_eq A D p x.src (some (x.dst,x.row))
      simp only [e]
      constructor
      · cases Sparse.ask (valAt col) D x.src (some (x.dst,x.row)) <;> rfl
      omega
    exact ⟨rfl,by dsimp only; omega⟩

end UMP.UnitCost.Columns
