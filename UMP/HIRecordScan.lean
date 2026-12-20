import UMP.HIRoundCount

/-! # Adding an auxiliary state to a metered early-exit traversal

A simulation preserves the returned state, the stop reason, the witness
and the exact pair count. It also propagates a predicate on the auxiliary
state even in the early-exit branch of a nested traversal.
-/

namespace UMP.HI.Meter.Augmented

variable {S V W : Type}

/-- Forget the payload on the result of the augmented scheduler. -/
def forget : Result (S × W) V → Result S V
  | .done t => .done t.1
  | .hit t j x y => .hit t.1 j x y

theorem forget_state (r : Result (S × W) V) : (forget r).state = r.state.1 := by
  cases r <;> rfl

def erasure (r : Scored (S × W) V) : Scored S V := (forget r.1,r.2)

def Good (P : S × W → Prop) (p : Scored (S × W) V) (q : Scored S V) :=
  erasure p = q ∧ P p.1.state

def Sim (P : S × W → Prop) (f : S × W → Scored (S × W) V) (g : S → Scored S V) :=
  ∀ z, P z → Good P (f z) (g z.1)

variable {P : S × W → Prop}

theorem Good.next {p : Scored (S × W) V} {q : Scored S V}
    {f : S × W → Scored (S × W) V} {g : S → Scored S V}
    (hp : Good P p q) (hf : Sim P f g) : Good P (seq p f) (seq q g) := by
  rcases p with ⟨z,c⟩
  rcases hp with ⟨rfl,inv⟩
  cases z with
  | hit => exact ⟨rfl,inv⟩
  | done z =>
    obtain ⟨eq,ok⟩ := hf z inv
    simp only [seq,erasure,forget]
    rw [← eq]
    exact ⟨rfl,ok⟩

variable {f : ℕ → S × W → Scored (S × W) V} {g : ℕ → S → Scored S V}

theorem sim_full (h : ∀ i, Sim P (f i) (g i)) (n : ℕ) :
    Sim P (full f n) (full g n) := by
  induction n with
  | zero => exact fun _ inv => ⟨rfl,inv⟩
  | succ n ih => exact fun z inv => (ih z inv).next (h n)

theorem sim_short (lim : S → ℕ) (h : ∀ i, Sim P (f i) (g i)) (n i : ℕ) :
    Sim P (short (fun z => lim z.1) f n i) (short lim g n i) := by
  induction n generalizing i with
  | zero => exact fun _ inv => ⟨rfl,inv⟩
  | succ n ih =>
    intro z inv
    rw [short,short]
    split
    · exact (h i z inv).next (ih (i+1))
    · exact ⟨rfl,inv⟩

end UMP.HI.Meter.Augmented
