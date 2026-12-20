import UMP.ShellOccupied

/-!
# Occupied transitions at the level of actual exposure spaces (§4.4)

The inputs here are the local cofactor equations, and the recording of a
changed child (or an inserted pair) by a step starting at its old level.
The tests on spans, their sufficiency with compatible supports, and the
inverse-matrix formulas follow from these inputs. The output spaces use
actual signed exposures, so this applies after a projection into V as well.
-/
namespace UMP.Shell.Fold

open Matrix

variable {F V E A I : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype I] [DecidableEq I] [DecidableEq E]
variable {D t m f p a l : ℕ} {P inside : Finset E} {e : E}
variable {wH wK : Finset E → V}

/-- Every nonzero prefix extension records a change of a particular object
by a gate at its old position. -/
def Records (A : Type*) (D p t m g : ℕ) (P : Finset E) (w : Finset E → V)
    (changed : Finset E → Prop) : Prop :=
  ∀ R, P ⊆ R → p + R.card = g → w R ≠ 0 → changed R →
    ∃ s : List (Gate D A), Extends p m g s ∧ ∃ x ∈ s, x.t = t

omit [DecidableEq E] in
theorem Occupied.excludes (o : Occupied D t m f) {g : ℕ} {changed : Finset E → Prop}
    (recorder : Records A D p t m g P wH changed) (hg : g < f)
    {R : Finset E} (sub : P ⊆ R) (level : p + R.card = g) (hn : wH R ≠ 0) :
    ¬ changed R := by
  intro hc
  obtain ⟨s,h,x,hx,ht⟩ := recorder R sub level hn hc
  exact o.prefix_fixed h hg hx ht

/-- A branch can contribute one direction, and only if its test succeeds. -/
def lineIf (F : Type*) [Field F] [Module F V] (x : V) (good : Prop) : Submodule F V :=
  Submodule.span F {y | y = x ∧ good}

private theorem lineIf_eq {L : Set V} {M : Submodule F V} {x : V} {good : Prop}
    (upper : ∀ y ∈ L, y ∈ M ∧ (y ≠ 0 → good ∧ ∃ c : F, y = c • x))
    (lower : good → ∃ c : F, c ≠ 0 ∧ c • x ∈ L) :
    Submodule.span F L = lineIf F x good ∧ Submodule.span F L ≤ M := by
  refine ⟨le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_),
    Submodule.span_le.mpr (fun y hy => (upper y hy).1)⟩
  · intro y hy
    by_cases hz : y = 0
    · rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨hg,c,rfl⟩ := (upper y hy).2 hz
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨rfl,hg⟩)
  · rintro y ⟨hy,hg⟩
    subst y
    obtain ⟨c,hc,hm⟩ := lower hg
    exact inv_smul_smul₀ hc x ▸
      (Submodule.span F L).smul_mem c⁻¹ (Submodule.subset_span hm)

/-- True supports after appending e. Initially do not assume that the old
prefix was nonzero. -/
def inserted (w : Finset E → V) (P : Finset E) (p f : ℕ) (e : E) : Set V :=
  {v | ∃ R, P ⊆ R ∧ p + R.card = f-1 ∧ e ∉ R ∧ w (insert e R) = v}

/-- Null equation for the enlarged t,f block, together with the signed
coefficient at the new terminal. No condition is imposed on the other
coordinates of the kernel vector except the null equation. -/
def EndEquation (B : Matrix I I F) (b : I → F) (embed : F × (I → F) →ₗ[F] V)
    (u : V) (c : F) : Prop :=
  ∃ (d : F) (y : I → F), d ≠ 0 ∧ u = embed (d*c,y) ∧
    B *ᵥ y = -((d*c) • b)

theorem EndEquation.normalize {B : Matrix I I F} {b : I → F}
    {embed : F × (I → F) →ₗ[F] V} {u : V} {c : F}
    (he : EndEquation B b embed u c) (hb : B.det ≠ 0) :
    ∃ d : F, d ≠ 0 ∧ u = (d*c) • embed (1, -(B⁻¹ *ᵥ b)) := by
  obtain ⟨d,y,hd,rfl,hy⟩ := he
  have hz := congrArg (fun x => B⁻¹ *ᵥ x) hy
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hb), one_mulVec,
    mulVec_neg, mulVec_smul, ← smul_neg] at hz
  refine ⟨d,hd,?_⟩
  rw [hz,← map_smul]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one]

/-- Appending a real pair, equation (4.5). Both containments use true
supersets of the fixed commitment. Prefix rigidity rules out reuse of e. -/
theorem Occupied.real_space (o : Occupied D t m f)
    (recorder : Records A D p t m (f-1) P wH (fun R => e ∈ R))
    (B : Matrix I I F) (hb : B.det ≠ 0) (b : I → F)
    (embed : F × (I → F) →ₗ[F] V) (contact : V →ₗ[F] F)
    (eqn : ∀ R, P ⊆ R → p + R.card = f-1 → e ∉ R →
      EndEquation B b embed (wH (insert e R)) (contact (wH R))) :
    Submodule.span F (inserted wH P p f e) =
      lineIf F (embed (1, -(B⁻¹ *ᵥ b))) (∃ v ∈ W F wH p (f-1) P, contact v ≠ 0) ∧
    Submodule.span F (inserted wH P p f e) ≤ W F wH p f P := by
  have hf := o.advance
  apply lineIf_eq
  · rintro _ ⟨R,hR,hg,he,rfl⟩
    constructor
    · apply Submodule.subset_span
      exact ⟨insert e R,hR.trans (Finset.subset_insert _ _),
        by rw [Finset.card_insert_of_notMem he]; omega,rfl⟩
    · intro hn
      obtain ⟨d,_,hd⟩ := (eqn R hR hg he).normalize hb
      refine ⟨⟨wH R,Submodule.subset_span ⟨R,hR,hg,rfl⟩,?_⟩,d*contact (wH R),hd⟩
      intro hz
      exact hn (by rw [hd,hz,mul_zero,zero_smul])
  · rintro ⟨v,hv,hn⟩
    obtain ⟨R,hR,hg,hc⟩ := realize contact hv hn
    have he : e ∉ R := o.excludes recorder (by omega) hR hg
      (fun he => hc (by rw [he,map_zero]))
    obtain ⟨d,hd,heq⟩ := (eqn R hR hg he).normalize hb
    exact ⟨_,mul_ne_zero hd hc,R,hR,hg,he,heq⟩

/-- Child K is replaced by S. Its old support remains exactly the
intersection of the prefix R with the interior of K. -/
def Compatible (inside P : Finset E) (p a g l : ℕ) (R S : Finset E) : Prop :=
  P ⊆ R ∧ p + R.card = g ∧ R ∩ inside = P ∩ inside ∧
    P ∩ inside ⊆ S ∧ S ⊆ inside ∧ a + S.card = l

def moved (w : Finset E → V) (inside P : Finset E) (p a g l : ℕ) : Set V :=
  {v | ∃ R S, Compatible inside P p a g l R S ∧ w (R ∪ S) = v}

theorem Compatible.merge {R S : Finset E} {g : ℕ}
    (h : Compatible inside P p a g l R S)
    (ht : a + (P ∩ inside).card = t) (hg : g+l = t+f) :
    P ⊆ R ∪ S ∧ p + (R ∪ S).card = f ∧
    (R ∪ S) ∩ inside = S ∧ Disjoint R (S \ (P ∩ inside)) := by
  obtain ⟨hr,hr',hi,hs,hs',hl⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := Restore.merge_child hi hs hs'
  exact ⟨hr.trans Finset.subset_union_left,by omega,h₁,h₂⟩

/-- Contact of the two lower spaces suffices. The inputs contain the
local signed row-deletion expansion and do not assume that any pair of
basis directions can be used as an actual exposure. -/
theorem Occupied.child_space (o : Occupied D t m f)
    (ht : a + (P ∩ inside).card = t) (lo : t < l) (hi : l < f)
    (recorder : Records A D p t m (D-l) P wH (fun R => R ∩ inside ≠ P ∩ inside))
    (valid : ∀ S, wK S ≠ 0 → S ⊆ inside)
    (B : Matrix I I F) (hb : B.det ≠ 0) (r : I)
    (embed : (I → F) →ₗ[F] V) (contact : V →ₗ[F] V →ₗ[F] F)
    (eqn : ∀ R S, Compatible inside P p a (D-l) l R S →
      ∃ d : F, d ≠ 0 ∧ wH (R ∪ S) =
        (d * contact (wK S) (wH R)) • embed (Restore.slotCofactor B r)) :
    Submodule.span F (moved wH inside P p a (D-l) l) =
      lineIf F (embed (B⁻¹ *ᵥ Pi.single r 1))
        (∃ u ∈ W F wK a l (P ∩ inside), ∃ v ∈ W F wH p (D-l) P, contact u v ≠ 0) ∧
    Submodule.span F (moved wH inside P p a (D-l) l) ≤ W F wH p f P := by
  have hcomp := o.comp
  apply lineIf_eq
  · rintro _ ⟨R,S,hs,rfl⟩
    obtain ⟨hr,hl,_⟩ := hs.merge ht (f := f) (by omega)
    refine ⟨Submodule.subset_span ⟨R ∪ S,hr,hl,rfl⟩,?_⟩
    intro hn
    obtain ⟨d,_,hd⟩ := eqn R S hs
    rw [Restore.slotCofactor_eq B r hb,map_smul,smul_smul] at hd
    obtain ⟨hR,hg,_,hS,_,hl'⟩ := hs
    refine ⟨⟨wK S,Submodule.subset_span ⟨S,hS,hl',rfl⟩,
      wH R,Submodule.subset_span ⟨R,hR,hg,rfl⟩,?_⟩,_,hd⟩
    intro hz
    exact hn (by rw [hd,hz,mul_zero,zero_mul,zero_smul])
  · rintro ⟨u,hu,v,hv,hn⟩
    obtain ⟨S,R,hS,hl,hR,hg,hc⟩ := realize_pair contact hu hv hn
    have hne : wK S ≠ 0 := fun hz => hc (by simp [hz])
    have hnr : wH R ≠ 0 := fun hz => hc (by simp [hz])
    have ho : R ∩ inside = P ∩ inside :=
      not_not.mp (o.excludes recorder (by omega) hR hg hnr)
    have hs : Compatible inside P p a (D-l) l R S :=
      ⟨hR,hg,ho,hS,valid S hne,hl⟩
    obtain ⟨d,hd,he⟩ := eqn R S hs
    rw [Restore.slotCofactor_eq B r hb,map_smul,smul_smul] at he
    exact ⟨_,mul_ne_zero (mul_ne_zero hd hc) hb,R,S,hs,he⟩

/-- If the child consumes the entire change then the prefix has its old
size and is P itself. The fixed exterior rescales every real exposure. -/
theorem inherited_space
    (hm : p + P.card = m) (ht : a + (P ∩ inside).card = m)
    (valid : ∀ S, wK S ≠ 0 → S ⊆ inside)
    (eqn : ∀ S, P ∩ inside ⊆ S → S ⊆ inside → a + S.card = f →
      ∃ d : F, d ≠ 0 ∧ wH (P ∪ S) = d • wK S) :
    Submodule.span F (moved wH inside P p a m f) = W F wK a f (P ∩ inside) ∧
    Submodule.span F (moved wH inside P p a m f) ≤ W F wH p f P := by
  refine ⟨le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_),
    Submodule.span_le.mpr ?_⟩
  · rintro _ ⟨R,S,⟨hR,hr,_,hs,hi,hl⟩,rfl⟩
    have he : P = R := Finset.eq_of_subset_of_card_le hR (by omega)
    subst R
    obtain ⟨d,_,hd⟩ := eqn S hs hi hl
    rw [hd]
    exact Submodule.smul_mem _ d (Submodule.subset_span ⟨S,hs,hl,rfl⟩)
  · rintro _ ⟨S,hs,hl,rfl⟩
    by_cases hz : wK S = 0
    · rw [hz]
      exact Submodule.zero_mem _
    have hi := valid S hz
    obtain ⟨d,hd,he⟩ := eqn S hs hi hl
    have hc : Compatible inside P p a m f P S := ⟨le_rfl,hm,rfl,hs,hi,hl⟩
    apply (inv_smul_smul₀ hd (wK S)) ▸ Submodule.smul_mem _ d⁻¹
    exact Submodule.subset_span ⟨P,S,hc,he⟩
  · rintro _ ⟨R,S,h,rfl⟩
    obtain ⟨hr,hl,_⟩ := h.merge ht (f := f) rfl
    exact Submodule.subset_span ⟨R ∪ S,hr,hl,rfl⟩

end UMP.Shell.Fold
