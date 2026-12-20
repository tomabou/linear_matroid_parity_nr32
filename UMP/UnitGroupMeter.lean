import UMP.UnitGroupTick

/-! # Charge-preserving projection through bounded loops and early exits -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}


open HI HI.Meter
variable {Y : Type} {f : X → Y}

def Same (f : X → Y) (p : X → Scored X V) (q : Y → Scored Y V) :=
  ∀ x, mapScore f (p x) = q (f x)

namespace Same
variable {p u : X → Scored X V} {q w : Y → Scored Y V}

theorem add (h : Same f p q) (k : ℕ) :
    Same f (fun x => toll k (p x)) (fun y => toll k (q y)) := by
  intro x
  dsimp only
  rw [← h x]
  generalize p x = t
  rcases t with ⟨z,c⟩
  cases z <;> rfl

theorem seq (h : Same f p q) (g : Same f u w) :
    Same f (fun x => Meter.seq (p x) u) (fun y => Meter.seq (q y) w) := by
  intro x
  dsimp only
  rw [← h x]
  generalize p x = t
  rcases t with ⟨z,c⟩
  cases z with
  | hit => rfl
  | done t =>
    simp only [Meter.seq,mapScore,← g t]
    generalize u t = v
    rcases v with ⟨r,j⟩
    cases r <;> rfl

variable {body : ℕ → X → Scored X V} {step : ℕ → Y → Scored Y V}

theorem full (h : ∀ i, Same f (body i) (step i)) (k : ℕ) :
    Same f (Meter.full body k) (Meter.full step k) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ i ih => exact ih.seq (h i)

theorem short {b : X → ℕ} {c : Y → ℕ} (e : ∀ x, b x = c (f x))
    (h : ∀ i, Same f (body i) (step i)) (k i : ℕ) :
    Same f (Meter.short b body k i) (Meter.short c step k i) := by
  induction k generalizing i with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro x
    rw [Meter.short,Meter.short,e]
    split
    · exact (h i).seq (ih (i+1)) x
    rfl
end Same

end UMP.UnitSearch.Direct
