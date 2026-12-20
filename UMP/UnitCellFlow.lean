import UMP.UnitSimulation

/-!
# A refinement rule for bounded memory and early exit

The representation is allowed to consume extra log slots during a scan.
Starting with as much space as the charge of the reference procedure
suffices. This is an invariant for the proof only. The implementation
reads no future charges or final states to decide whether to continue.
-/
namespace UMP.UnitCost.ProbeCell
open HI HI.Meter UnitSearch

variable {X Y V : Type} {R : X → Y → Prop} {free : X → ℕ}

inductive Match (R : X → Y → Prop) : HI.Result X V → HI.Result Y V → Prop
  | done {x y} : R x y → Match R (.done x) (.done y)
  | hit {x y i a b} : R x y → Match R (.hit x i a b) (.hit y i a b)

structure Accounts (R : X → Y → Prop) (free : X → ℕ) (x : X)
    (t : Scored X V) (u : Scored Y V) : Prop where
  result : Match R t.1 u.1
  fee : t.2 ≤ u.2
  space : free x ≤ free t.1.state + u.2

def Refines (R : X → Y → Prop) (free : X → ℕ)
    (f : X → Scored X V) (g : Y → Scored Y V) : Prop :=
  ∀ x y, R x y → (g y).2 ≤ free x → Accounts R free x (f x) (g y)

namespace Refines
variable {f f' : X → Scored X V} {g g' : Y → Scored Y V}

theorem skip : Refines R free (fun x => (HI.Result.done x,0) : X → Scored X V)
    (fun y => (HI.Result.done y,0)) :=
  fun _ _ h _ => ⟨.done h,le_rfl,le_rfl⟩

theorem add (h : Refines R free f g) (w : ℕ) :
    Refines R free (fun x => toll w (f x)) (fun y => toll w (g y)) := by
  intro x y m room
  obtain ⟨a,b,c⟩ := h x y m ((Nat.le_add_right _ w).trans room)
  exact ⟨a,Nat.add_le_add_right b w,c.trans (Nat.add_le_add_left (Nat.le_add_right _ w) _)⟩

theorem seq (h : Refines R free f g) (z : Refines R free f' g') :
    Refines R free (fun x => Meter.seq (f x) f') (fun y => Meter.seq (g y) g') := by
  intro x y m room
  dsimp only at room ⊢
  have low : (g y).2 ≤ free x := by
    generalize g y = t at room ⊢
    obtain ⟨t,k⟩ := t
    cases t <;> simp only [Meter.seq] at room ⊢ <;> omega
  obtain ⟨a,b,c⟩ := h x y m low
  generalize f x = t, g y = v at room a b c ⊢
  obtain ⟨t,k⟩ := t
  obtain ⟨v,l⟩ := v
  dsimp only at a b c
  cases a with
  | hit ok => exact ⟨.hit ok,b,c⟩
  | @done i j ok =>
    dsimp only [Meter.seq] at room
    dsimp only [HI.Result.state] at c
    obtain ⟨p,q,r⟩ := z i j ok (by omega)
    refine ⟨p,Nat.add_le_add b q,?_⟩
    dsimp only [Meter.seq]
    omega

theorem full {a : ℕ → X → Scored X V} {b : ℕ → Y → Scored Y V}
    (h : ∀ i, Refines R free (a i) (b i)) (n : ℕ) :
    Refines R free (Meter.full a n) (Meter.full b n) := by
  induction n with
  | zero => exact skip
  | succ n ih => exact ih.seq (h n)

theorem short {a : ℕ → X → Scored X V} {b : ℕ → Y → Scored Y V}
    {u : X → ℕ} {v : Y → ℕ} (lim : ∀ x y, R x y → u x = v y)
    (h : ∀ i, Refines R free (a i) (b i)) (n i : ℕ) :
    Refines R free (Meter.short u a n i) (Meter.short v b n i) := by
  induction n generalizing i with
  | zero => exact skip
  | succ n ih =>
    intro x y m room
    rw [Meter.short] at room
    rw [Meter.short,Meter.short,lim x y m]
    split
    · rename_i l
      rw [ite_eq_left l] at room
      exact (h i).seq (ih (i+1)) x y m room
    · exact ⟨.done m,le_rfl,le_rfl⟩

end Refines
end UMP.UnitCost.ProbeCell
