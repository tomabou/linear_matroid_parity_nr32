import UMP.HIHitFree

/-! # Numerical validation from the hit table alone -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

open Peel

/-- Scalar work of the residual Gaussian scan, excluding support peeling. -/
def scanBound {V : Type} [DecidableEq V] (B : V → V → F) (R C : Finset V) :=
  (rest B R C).card * (2*R.card*R.card + 3*R.card + 1)

/-- No access to the input matrix or to the initial dictionary. -/
def localTest (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (v : UMP.Selection n) : Bool × ℕ :=
  let R := required t s v
  let C := incoming t s v
  let a := Peel.solve serial serial_inj (fun x y => t.A y x) C R
  if a.1 then
    let b := Peel.solve serial serial_inj t.A (R ∪ (liveRoots t).image (unitRow n N)) C
    (b.1,a.2 + b.2)
  else (false,a.2)

theorem local_spec (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let v := project s t x y
    let R := required t s v
    let C := incoming t s v
    let U := R ∪ (liveRoots t).image (unitRow n N)
    let z := localTest s t v
    (z.1 = true ↔ Independent A v) ∧
    z.2 ≤ scanBound (fun x y => t.A y x) C R + scanBound t.A U C := by
  intro v R C U
  have a := solve_spec serial serial_inj (fun x y => t.A y x) C R
  have b := solve_spec serial serial_inj t.A U C
  have h : Independent A v ↔ Free (fun x y => t.A y x) C R ∧ Free t.A U C :=
    hit_free hs bound hit
  simp only [localTest]
  rw [h,← a.1,← b.1]
  split
  · next ok =>
    rw [and_iff_right ok]
    exact ⟨Iff.rfl,Nat.add_le_add a.2 b.2⟩
  · next no =>
    exact ⟨⟨fun h => (by cases h),fun h => (no h.1).elim⟩,a.2.trans (Nat.le_add_right _ _)⟩

theorem local_eq (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let v := s ∆ UMP.Reserve.names (t.path x ++ t.path y)
    (localTest s t v).1 = rankTest A v := by
  exact Bool.eq_iff_iff.mpr ((local_spec hs bound hit).1.trans rankTest_iff.symm)

theorem local_shortest (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (ok : (localTest s t (project s t x y)).1 = true) :
    Shortest A s (project s t x y) :=
  hit_shortest hs bound hit ((hit_check hs bound hit).trans ((local_eq hs bound hit).symm.trans ok))

/-- Rejection implies a nonempty set with no row that can force a
column, in one of the two explicitly computed orientations. -/
theorem rejected_core (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (bad : ¬ Independent A (project s t x y)) :
    let v := project s t x y
    let R := required t s v
    let C := incoming t s v
    let U := R ∪ (liveRoots t).image (unitRow n N)
    (rest (fun x y => t.A y x) C R).Nonempty ∨ (rest t.A U C).Nonempty := by
  intro v R C U
  by_contra! empty
  apply bad
  apply (hit_free hs bound hit).mpr
  constructor
  · apply free_rest.mp
    rw [show rest (fun x y => t.A y x) C R = ∅ from empty.1]
    simp [Free]
  · apply free_rest.mp
    rw [show rest t.A U C = ∅ from empty.2]
    simp [Free]

end UMP.HI.Reverse
