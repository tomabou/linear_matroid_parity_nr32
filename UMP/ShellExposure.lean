import UMP.ShellPath
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Exposure spaces, witnesses and their stable generators (§§3.4, 5.3)

The ambient module is arbitrary. In the coordinate application `x i` is
the i-th unit vector and `w Q` the projected signed cofactor of Q. A free
block is described by proportionality modulo W, so both membership and
normalization refer to the original raw vectors, not to a moving basis.
-/
namespace UMP.Shell

variable {F V ι E : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Actual supersets at a specified exposure level. -/
def Raw (w : Finset E → V) (p f : ℕ) (P : Finset E) : Set V :=
  {v | ∃ Q, P ⊆ Q ∧ p + Q.card = f ∧ w Q = v}

/-- Equation (3.2). -/
def W (F : Type*) [Field F] [Module F V] (w : Finset E → V)
    (p f : ℕ) (P : Finset E) : Submodule F V :=
  Submodule.span F (Raw w p f P)

variable {w : Finset E → V} {p f : ℕ} {P Q : Finset E}

theorem shrink (h : P ⊆ Q) : W F w p f Q ≤ W F w p f P := by
  apply Submodule.span_mono
  rintro _ ⟨R,hR,hf,rfl⟩
  exact ⟨R,h.trans hR,hf,rfl⟩

theorem below (h : f < p + P.card) : W F w p f P = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro _ ⟨R,hR,hf,rfl⟩
  have hc := Finset.card_le_card hR
  omega

theorem current : W F w p (p+P.card) P = Submodule.span F {w P} := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨R,hR,hf,rfl⟩
    have he := Finset.eq_of_subset_of_card_le hR (by omega)
    rw [← he]
    exact Set.mem_singleton _
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    exact Submodule.subset_span (s := Raw w p (p+P.card) P) ⟨P, le_rfl, rfl, rfl⟩

/-- A successful test on a basis direction has an actual superset witness.
No claim is made that the direction itself is attained. -/
theorem realize (z : V →ₗ[F] F) {v : V}
    (hv : v ∈ W F w p f P) (hn : z v ≠ 0) :
    ∃ Q, P ⊆ Q ∧ p + Q.card = f ∧ z (w Q) ≠ 0 := by
  by_contra h
  have hle : W F w p f P ≤ LinearMap.ker z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨R,hR,hf,rfl⟩
    exact LinearMap.mem_ker.mpr <| by
      by_contra he
      exact h ⟨R,hR,hf,he⟩
  exact hn (LinearMap.mem_ker.mp (hle hv))

/-- The two ordered substitutions used by (4.6), for two independent choices
of supports. Compatibility of their interiors is a separate shell condition. -/
theorem realize_pair {E' : Type*} {w' : Finset E' → V} {P' : Finset E'} {p' f' : ℕ}
    (A : V →ₗ[F] V →ₗ[F] F) {u v : V}
    (hu : u ∈ W F w p f P) (hv : v ∈ W F w' p' f' P') (hne : A u v ≠ 0) :
    ∃ Q Q', P ⊆ Q ∧ p + Q.card = f ∧ P' ⊆ Q' ∧ p' + Q'.card = f' ∧
      A (w Q) (w' Q') ≠ 0 := by
  obtain ⟨Q,hQ,hf,h⟩ := realize (A.flip v) hu hne
  obtain ⟨Q',hQ',hf',h'⟩ := realize (A (w Q)) hv h
  exact ⟨Q,Q',hQ,hf,hQ',hf',h'⟩

section Ratio
variable (x : ι → V)

/-- A ratio in the quotient by the exposure space. -/
def Linked (D : Submodule F V) (i j : ι) : Prop :=
  ∃ a : F, a ≠ 0 ∧ x i - a • x j ∈ D

variable {x} {D D' : Submodule F V} {i j k : ι}

theorem Linked.refl (x : ι → V) (D : Submodule F V) (i : ι) :
    Linked x D i i := ⟨1,one_ne_zero, by simp⟩

theorem Linked.mono (h : Linked x D' i j) (hle : D' ≤ D) : Linked x D i j := by
  obtain ⟨a,ha,h₁⟩ := h
  exact ⟨a,ha,hle h₁⟩

theorem Linked.symm (h : Linked x D i j) : Linked x D j i := by
  obtain ⟨a,ha,h₁⟩ := h
  refine ⟨a⁻¹,inv_ne_zero ha,?_⟩
  have hm := D.neg_mem (D.smul_mem a⁻¹ h₁)
  rw [smul_sub, inv_smul_smul₀ ha, neg_sub] at hm
  exact hm

theorem Linked.trans (h : Linked x D i j) (h' : Linked x D j k) :
    Linked x D i k := by
  obtain ⟨a,ha,h₁⟩ := h
  obtain ⟨b,hb,h₂⟩ := h'
  refine ⟨a*b,mul_ne_zero ha hb,?_⟩
  have hm := D.add_mem h₁ (D.smul_mem a h₂)
  rw [smul_sub, sub_add_sub_cancel, ← mul_smul] at hm
  exact hm

theorem Linked.forced (h : Linked x D i j) (hj : x j ∈ D) : x i ∈ D := by
  obtain ⟨a,_,h₁⟩ := h
  have hm := D.add_mem h₁ (D.smul_mem a hj)
  simpa only [sub_add_cancel] using hm

/-- No rescaling of a surviving adjacency is needed. -/
theorem ratio_inherited (hle : D' ≤ D) (hj : x j ∉ D) {a b : F}
    (h : x i - a • x j ∈ D) (h' : x i - b • x j ∈ D') : a = b := by
  have hm := D.sub_mem (hle h') h
  rw [sub_sub_sub_cancel_left, ← sub_smul] at hm
  by_contra he
  exact hj ((D.smul_mem_iff (sub_ne_zero.mpr he)).mp hm)


/-- The component containing i, in persistent coordinate order. -/
noncomputable def chain (x : ι → V) (D : Submodule F V) (l : List ι) (i : ι) :
    List ι := by
  classical
  exact l.filter (fun j => decide (Linked x D i j))

theorem mem_chain {l : List ι} : j ∈ chain x D l i ↔ j ∈ l ∧ Linked x D i j := by
  classical
  simp [chain]

/-- Restriction of a free block is literally an order-preserving subsequence. -/
theorem chain_restrict (hle : D' ≤ D) (l : List ι) (i : ι) :
    ∃ p : ι → Bool, chain x D' l i = kept p (chain x D l i) := by
  classical
  refine ⟨fun j => decide (Linked x D' i j), ?_⟩
  unfold chain kept
  rw [List.filter_filter]
  apply congrArg (fun p : ι → Bool => l.filter p)
  funext j
  by_cases h : Linked x D' i j
  · simp [h,h.mono hle]
  · simp [h]

variable [DecidableEq ι]

/-- For every new component one can use its old in-place chain.
The cost is the number of actual new/deleted adjacencies. -/
theorem chain_change (hle : D' ≤ D) (l : List ι) (i : ι) :
    edits (adj (chain x D l i)) (adj (chain x D' l i)) ≤
      3 * ((chain x D l i).length - (chain x D' l i).length) := by
  obtain ⟨p,hp⟩ := chain_restrict (x := x) hle l i
  rw [hp]
  have h := sizes p (chain x D l i)
  have he := adj_keep p (chain x D l i)
  omega

end Ratio
end UMP.Shell
