import UMP.HIContactInput
import UMP.HILocalTest

/-! # Executable grade-by-grade independence test on the actual HI table -/

namespace UMP.HI.Peel
open Finset
variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F]

def part (g : V → ℤ) (S : Finset V) (l : ℤ) := S.filter fun z => g z = l

def grouped (key : V → ℕ) (inj : Function.Injective key)
    (B : V → V → F) (g : V → ℤ) (R C : Finset V) : Bool × ℕ :=
  let f := fun l => solve key inj B (part g R l) (part g C l)
  let Z := C.image g
  (decide (∀ l ∈ Z, (f l).1 = true), ∑ l ∈ Z, (f l).2)

def groupBill (B : V → V → F) (g : V → ℤ) (R C : Finset V) :=
  ∑ l ∈ C.image g, Reverse.scanBound B (part g R l) (part g C l)

theorem grouped_spec (key : V → ℕ) (inj : Function.Injective key)
    (B : V → V → F) (g : V → ℤ) (R C : Finset V) :
    let z := grouped key inj B g R C
    (z.1 = true ↔ BlockFree B g R C) ∧ z.2 ≤ groupBill B g R C := by
  simp only [grouped,decide_eq_true_eq]
  constructor
  · exact forall_congr' fun l => forall_congr' fun _ =>
      (solve_spec key inj B (part g R l) (part g C l)).1
  · exact sum_le_sum fun l _ => (solve_spec key inj B (part g R l) (part g C l)).2

theorem groupBill_bound (B : V → V → F) (g : V → ℤ) (R C : Finset V) {w : ℕ}
    (width : ∀ l ∈ C.image g, (part g R l).card ≤ w) :
    groupBill B g R C ≤ C.card * (2*w*w + 3*w + 1) := by
  have count : ∑ l ∈ C.image g, (part g C l).card = C.card := by
    simpa only [part] using (card_eq_sum_card_image g C).symm
  calc
    groupBill B g R C ≤ ∑ l ∈ C.image g, (part g C l).card * (2*w*w + 3*w + 1) := by
      apply sum_le_sum
      intro l hl
      have h := width l hl
      apply Nat.mul_le_mul (card_le_card (rest_spec _ _ _).1)
      gcongr
    _ = _ := by rw [← sum_mul,count]

end UMP.HI.Peel

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset Frozen Model.Frame Augment Peel
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

def gradedTest (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (j : ℕ) (x y : Vertex n r (N+1)) : Bool × ℕ :=
  let v := project s t x y
  let R := required t s v
  let C := incoming t s v
  let B := diagonalTable s t j x y
  let g := levels s t j x y
  let a := grouped serial serial_inj (fun x y => B y x) g C R
  if a.1 then
    let b := grouped serial serial_inj B g (R ∪ (liveRoots t).image (unitRow n N)) C
    (b.1,a.2 + b.2)
  else (false,a.2)

theorem graded_spec (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let v := project s t x y
    let R := required t s v
    let C := incoming t s v
    let U := R ∪ (liveRoots t).image (unitRow n N)
    let B := diagonalTable s t j x y
    let g := levels s t j x y
    let z := gradedTest s t j x y
    (z.1 = true ↔ Independent A v) ∧
      z.2 ≤ groupBill (fun x y => B y x) g C R + groupBill B g U C := by
  intro v R C U B g
  have a := grouped_spec serial serial_inj (fun x y => B y x) g C R
  have b := grouped_spec serial serial_inj B g U C
  have h : Independent A v ↔ BlockFree (fun x y => B y x) g C R ∧ BlockFree B g U C :=
    graded_independent hs bound hit
  simp only [gradedTest]
  rw [h,← a.1,← b.1]
  split
  · next ok =>
    rw [and_iff_right ok]
    exact ⟨Iff.rfl,Nat.add_le_add a.2 b.2⟩
  · next no =>
    exact ⟨⟨fun h => (by cases h),fun h => (no h.1).elim⟩,a.2.trans (Nat.le_add_right _ _)⟩

theorem graded_shortest (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    (gradedTest s t j x y).1 = true ↔ Shortest A s (project s t x y) := by
  rw [(graded_spec hs bound hit).1]
  obtain ⟨card,dist⟩ := hit_shape hs bound hit
  exact ⟨fun hv => ⟨⟨hv,card⟩,fun _ g =>
    dist.le.trans ((hit_ready hs bound hit).2.2 _ g)⟩,fun a => a.1.1⟩

end UMP.HI.Reverse
