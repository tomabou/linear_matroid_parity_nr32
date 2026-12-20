import UMP.ShellLiveSpace

/-! # Computing the live transfer mask from the changing rows of the shell -/

namespace UMP.Shell.Phase

open UMP.Connect UMP.Connect.Tower UMP.Restore
variable {K E X I R V U : Type} [Field K] [AddCommGroup X] [Module K X] [DecidableEq E]

/-- The prefix supply gives (4.1). The selected rows at each predecessor
entrance are tested on successor coordinates by the transfer forms.
The final two fields describe direct successor contacts. -/
structure Layer (K E X I C : Type) [Field K] [AddCommGroup X] [Module K X] where
  lower : Offer E X
  entry : I → X →ₗ[K] K
  exit : I → Offer E X
  link : I → C → X →ₗ[K] K
  ends : C → Offer E X
  pair : C → C → X →ₗ[K] X →ₗ[K] K

structure Frame (E X I C R : Type) where
  fixed : Finset E
  lower : R → X
  exit : I → R → X
  ends : C → R → X

variable {C : Type} {L : Layer K E X I C} {z y : Frame E X I C R}

structure Fits (L : Layer K E X I C) (z : Frame E X I C R) : Prop where
  lower : Exact K L.lower z.fixed z.lower
  exit : ∀ i, Exact K (L.exit i) z.fixed (z.exit i)
  ends : ∀ c, Exact K (L.ends c) z.fixed (z.ends c)

def Layer.full (L : Layer K E X I C) (P : Finset E) : Frame E X I C (Finset E) :=
  ⟨P,L.lower.full P,fun i => (L.exit i).full P,fun c => (L.ends c).full P⟩

theorem Layer.full_fits (L : Layer K E X I C) (P : Finset E) : Fits L (L.full P) :=
  ⟨full_exact _ _,fun _ => full_exact _ _,fun _ => full_exact _ _⟩

def Layer.incoming (L : Layer K E X I C) (z : Frame E X I C R) (i : I) (r : R) :=
  L.entry i (z.lower r)

def Layer.transfer (L : Layer K E X I C) (z : Frame E X I C R) (a : I × R) (c : C) :=
  L.link a.1 c (z.exit a.1 a.2)

def Layer.reaches (L : Layer K E X I C) (P : Finset E) (i : I) :=
  ∃ T, L.lower.admits P T ∧ L.entry i (L.lower.value T) ≠ 0

def Layer.arrives (L : Layer K E X I C) (P : Finset E) (c : C) :=
  ∃ i, L.reaches P i ∧ ∃ T, (L.exit i).admits P T ∧
    L.link i c ((L.exit i).value T) ≠ 0

theorem Fits.entry (h : Fits L z) (i : I) :
    Beta.Live (L.incoming z) i ↔ L.reaches z.fixed i :=
  h.lower (L.entry i)

theorem Layer.arrives_back {P Q : Finset E} {c : C} (h : L.arrives Q c)
    (pq : P ⊆ Q) : L.arrives P c := by
  rcases h with ⟨i,⟨T,ht,ne⟩,S,hs,nz⟩
  exact ⟨i,⟨T,L.lower.mono pq _ ht,ne⟩,S,(L.exit i).mono pq _ hs,nz⟩

variable [Fintype R] [DecidableEq K]

/-- Keep the row addresses fixed across changes to entrance activity. -/
def Layer.activeRows (L : Layer K E X I C) (z : Frame E X I C R) (a : I × R) : C → K :=
  if ∃ t, L.incoming z a.1 t ≠ 0 then L.transfer z a else 0

omit [DecidableEq E] in
theorem active_row (L : Layer K E X I C) (z : Frame E X I C R) (a : I × R)
    (h : Beta.Live (L.incoming z) a.1) : L.activeRows z a = L.transfer z a :=
  ite_eq_left (c := ∃ t, L.incoming z a.1 t ≠ 0) h

omit [DecidableEq E] in
theorem dead_row (L : Layer K E X I C) (z : Frame E X I C R) (a : I × R)
    (h : ¬Beta.Live (L.incoming z) a.1) : L.activeRows z a = 0 :=
  ite_eq_right (c := ∃ t, L.incoming z a.1 t ≠ 0) h

theorem Fits.live (h : Fits L z) (c : C) :
    Live (L.activeRows z) c ↔ L.arrives z.fixed c := by
  constructor
  · rintro ⟨a,nz⟩
    by_cases hi : Beta.Live (L.incoming z) a.1
    · rw [active_row L z a hi] at nz
      exact ⟨a.1,(h.entry _).mp hi,(h.exit _ (L.link _ c)).mp ⟨a.2,nz⟩⟩
    · rw [dead_row L z a hi] at nz
      exact (nz rfl).elim
  · rintro ⟨i,hi,ex⟩
    obtain ⟨r,hr⟩ := (h.exit i (L.link i c)).mpr ex
    exact ⟨(i,r),by rw [active_row L z (i,r) ((h.entry i).mpr hi)]; exact hr⟩

def Layer.touch (L : Layer K E X I C) (z : Frame E X I C R) (a b : C) : Bool :=
  decide (∃ r t, L.pair a b (z.ends a r) (z.ends b t) ≠ 0)

theorem Fits.touch (h : Fits L z) (a b : C) : L.touch z a b ↔
    Coupled (L.ends a) (L.ends b) z.fixed (L.pair a b) := by
  rw [Layer.touch,decide_eq_true_iff]
  exact coupled_iff (h.ends a) (h.ends b) _

theorem Fits.loss (h : Fits L z) (k : Fits L y) (pq : z.fixed ⊆ y.fixed)
    (a b : C) (on : L.touch y a b) : L.touch z a b :=
  (h.touch a b).mpr (((k.touch a b).mp on).back pq)

end UMP.Shell.Phase
