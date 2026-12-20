import UMP.ShellPropagate

/-!
# Occupied update from local scalar identities

This statement plugs the actual equations into the three-branch argument.
A snapshot provides a change list, including the changes of any particular
child and the direct lines used. No assumption mentions the result of a
span test or the output space at the requested level.
-/
namespace UMP.Shell.Fold

open Matrix

variable {F V E A J I : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [DecidableEq E] [Fintype I] [DecidableEq I]
variable {D t m f p : ℕ} {P : Finset E} {w : Finset E → V}

/-- Matching and change accounting at the current commitment. -/
def Snapshots (A : Type*) (D p m : ℕ) (P : Finset E) (w : Finset E → V)
    (direct : E → Option ℕ) (inside : J → Finset E) (base : J → ℕ) : Prop :=
  ∀ Q, P ⊆ Q → w Q ≠ 0 → ∃ s : List (Gate D A),
    Extends p m (p + Q.card) s ∧
    (∀ x ∈ s,
      (∃ e ∈ Q, e ∉ P ∧ direct e = some x.t ∧ x.u = x.t+1 ∧ 2*x.t < D) ∨
      (∃ i, base i + (P ∩ inside i).card = x.t ∧ base i + (Q ∩ inside i).card = x.u ∧
        (x.t+x.u < D ∨ x.t ≤ m))) ∧
    (∀ e u, e ∉ P → direct e = some u → e ∈ Q → ∃ x ∈ s, x.t = u) ∧
    (∀ i, Q ∩ inside i ≠ P ∩ inside i → ∃ x ∈ s, x.t = base i + (P ∩ inside i).card)

/-- Equation (4.7). The row exists only for a child at t. Its direction
is shared across all eligible levels at which the lower contact succeeds. -/
noncomputable def slotSpace (B : Matrix I I F) (embed : (I → F) →ₗ[F] V)
    (contact : V →ₗ[F] V →ₗ[F] F)
    (wK wH : Finset E → V) (P inside : Finset E) (p a t D l : ℕ)
    (row : a + (P ∩ inside).card = t → I) : Submodule F V :=
  if h : a + (P ∩ inside).card = t then
    lineIf F (embed (B⁻¹ *ᵥ Pi.single (row h) 1))
      (∃ u ∈ W F wK a l (P ∩ inside), ∃ v ∈ W F wH p (D-l) P, contact u v ≠ 0)
  else ⊥

/-- Full occupied-layer equality conditional on local cofactor expansions.
The common matrix B may have an empty index set. Every reported direction
comes from a genuine superset and the description is exhaustive. -/
theorem Occupied.update (o : Occupied D t m f) (hp : p + P.card = m)
    (direct : E → Option ℕ) (inside : J → Finset E) (base : J → ℕ)
    (snap : Snapshots A D p m P w direct inside base)
    (wK : J → Finset E → V) (valid : ∀ i S, wK i S ≠ 0 → S ⊆ inside i)
    (B : Matrix I I F) (hb : B.det ≠ 0)
    (b : E → I → F) (liftEnd : E → F × (I → F) →ₗ[F] V)
    (z : E → V →ₗ[F] F) (liftSlot : (I → F) →ₗ[F] V)
    (contact : V →ₗ[F] V →ₗ[F] F)
    (row : ∀ i, base i + (P ∩ inside i).card = t → I)
    (append_eq : ∀ e, e ∉ P → direct e = some t →
      ∀ R, P ⊆ R → p + R.card = f-1 → e ∉ R →
        EndEquation B (b e) (liftEnd e) (w (insert e R)) (z e (w R)))
    (delete_eq : ∀ i (h : base i + (P ∩ inside i).card = t) l, t < l → l < f → m ≤ D-l →
      ∀ R S, Compatible (inside i) P p (base i) (D-l) l R S →
        ∃ d : F, d ≠ 0 ∧ w (R ∪ S) =
          (d * contact (wK i S) (w R)) • liftSlot (Restore.slotCofactor B (row i h)))
    (outer_eq : ∀ i, base i + (P ∩ inside i).card = m →
      ∀ S, P ∩ inside i ⊆ S → S ⊆ inside i → base i + S.card = f →
        ∃ d : F, d ≠ 0 ∧ w (P ∪ S) = d • wK i S) :
    W F w p f P =
      (⨆ e, ⨆ (_ : e ∉ P ∧ direct e = some t),
        lineIf F (liftEnd e (1, -(B⁻¹ *ᵥ b e))) (∃ v ∈ W F w p (f-1) P, z e v ≠ 0)) ⊔
      (⨆ i, ⨆ l, ⨆ (_ : base i + (P ∩ inside i).card = t ∧ t < l ∧ l < f ∧ m ≤ D-l),
        slotSpace B liftSlot contact (wK i) w P (inside i) p (base i) t D l (row i)) ⊔
      (⨆ i, ⨆ (_ : base i + (P ∩ inside i).card = m),
        W F (wK i) (base i) f (P ∩ inside i)) := by
  refine o.propagate (A := A) direct inside base
    (fun e => lineIf F (liftEnd e (1, -(B⁻¹ *ᵥ b e))) (∃ v ∈ W F w p (f-1) P, z e v ≠ 0))
    (fun i l => slotSpace B liftSlot contact (wK i) w P (inside i) p (base i) t D l (row i))
    (fun i => W F (wK i) (base i) f (P ∩ inside i)) ?_ ?_ ?_ ?_
  · intro Q hQ hf hn
    obtain ⟨s,he,h,_⟩ := snap Q hQ hn
    exact ⟨s,hf ▸ he,h⟩
  · rintro e ⟨hP,hd⟩
    refine o.real_space (A := A) ?_ B hb (b e) (liftEnd e) (z e) (append_eq e hP hd)
    intro R hr hg hn he
    obtain ⟨s,hs,_,h,_⟩ := snap R hr hn
    exact ⟨s,hg ▸ hs,h e t hP hd he⟩
  · rintro i l ⟨hi,lo,up,hm⟩
    dsimp only [slotSpace]
    rw [dite_eq_left hi]
    refine o.child_space (A := A) hi lo up ?_ (valid i) B hb (row i hi)
      liftSlot contact (delete_eq i hi l lo up hm)
    intro R hr hg hn hne
    obtain ⟨s,hs,_,_,h⟩ := snap R hr hn
    obtain ⟨x,hx,ht⟩ := h i hne
    exact ⟨s,hg ▸ hs,x,hx,ht.trans hi⟩
  · intro i hi
    exact inherited_space hp hi (valid i) (outer_eq i hi)

end UMP.Shell.Fold
