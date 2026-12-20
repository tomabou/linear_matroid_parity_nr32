import UMP.HIShellPrefix
import UMP.HIShellLinkCofactor

/-! # Static menus suffice after *any* sequence of previous replacements

We keep the successful singleton mask and every block height. A nonzero
linear test is needed only in a context that has already succeeded.
-/
namespace UMP.HI.Face.Stair
open Finset
variable {n : ℕ} {I V F : Type} [DecidableEq I] [Field F] [AddCommGroup V] [Module F V]
    (g : Fin n → I) (m : Menu I n) (x : I → Selection n → V)

def patch (Q : Selection n) (i : I) (R : Selection n) := Q \ block g i ∪ R

theorem part_self (Q : Selection n) (i : I) {R : Selection n} (sub : R ⊆ block g i) :
    part g (patch g Q i R) i = R := by
  ext a
  simp only [part,patch,mem_union,mem_sdiff,mem_inter]
  exact ⟨fun h => h.1.resolve_left fun c => c.2 h.2,fun h => ⟨Or.inr h,sub h⟩⟩

theorem part_other (Q : Selection n) {i j : I} (ne : j ≠ i)
    {R : Selection n} (sub : R ⊆ block g i) :
    part g (patch g Q i R) j = part g Q j := by
  ext a
  simp only [part,patch,mem_union,mem_sdiff,mem_inter]
  have dis (e : a ∈ block g j) : a ∉ block g i :=
    fun f => ne ((mem_filter.mp e).2.symm.trans (mem_filter.mp f).2)
  exact ⟨fun h => ⟨(h.1.resolve_right fun c => dis h.2 (sub c)).1,h.2⟩,
    fun h => ⟨Or.inl ⟨h.1,dis h.2⟩,h.2⟩⟩

/-- Only genuine witnesses of the specified height are used as generators. -/
def Spans (F : Type) [Field F] [Module F V] : Prop :=
  ∀ i (R : Selection n), R ⊆ block g i → 0 < R.card →
    x i R ∈ Submodule.span F {z | ∃ U ∈ m i R.card,
      U ⊆ block g i ∧ U.card = R.card ∧ x i U = z}

def Tests (F : Type) [Field F] [Module F V] (D : ℕ) (ok : Selection n → Prop) : Prop :=
  ∀ Q, Q.card = D → ok Q → ∀ i, 0 < size g Q i →
    ∃ z : V →ₗ[F] F, ∀ R : Selection n, R ⊆ block g i → R.card = size g Q i →
      (ok (patch g Q i R) ↔ z (x i R) ≠ 0)

variable {ok : Selection n → Prop} {D : ℕ} {P Q : Selection n}

theorem single (sp : Spans g m x F) (test : Tests g x F D ok)
    (num : Q.card = D) (good : ok Q) (i : I) (hi : 0 < size g Q i) :
    ∃ R ∈ m i (size g Q i), R ⊆ block g i ∧ R.card = size g Q i ∧ ok (patch g Q i R) := by
  obtain ⟨z,hz⟩ := test Q num good i hi
  have inc : part g Q i ⊆ block g i := inter_subset_right
  have nz : z (x i (part g Q i)) ≠ 0 := by
    apply (hz _ inc rfl).mp
    rwa [patch,part,sdiff_union_inter]
  by_contra bad
  apply nz
  apply LinearMap.mem_ker.mp
  refine (Submodule.span_le.mpr ?_ : Submodule.span F _ ≤ LinearMap.ker z) (sp i _ inc hi)
  rintro _ ⟨R,mem,sub,eq,rfl⟩
  apply LinearMap.mem_ker.mpr
  exact of_not_not fun ne => bad ⟨R,mem,sub,eq,(hz _ sub eq).mpr ne⟩

variable [Fintype I]

theorem normalize (sp : Spans g m x F) (test : Tests g x F D ok)
    (num : Q.card = D) (good : ok Q) (gr : Grow g P Q) (old : Live g m P) :
    ∃ U, ok U ∧ Grow g P U ∧ (∀ i, size g U i = size g Q i) ∧ Live g m U := by
  suffices aux : ∀ J : Finset I, ∃ U, ok U ∧ Grow g P U ∧
      (∀ i, size g U i = size g Q i) ∧
      ∀ i ∈ J, 0 < size g U i → part g U i ∈ m i (size g U i) by
    simpa [Live] using aux univ
  intro J
  induction J using Finset.induction_on with
  | empty => exact ⟨Q,good,gr,fun _ => rfl,by simp⟩
  | @insert i J fresh ih =>
    obtain ⟨U,okU,grU,lenU,doneU⟩ := ih
    by_cases diff : part g P i = part g U i
    · refine ⟨U,okU,grU,lenU,?_⟩
      intro j mem
      rcases mem_insert.mp mem with rfl|mem
      · simp only [size,← diff]
        exact old _
      · exact doneU _ mem
    have lt := (grU i).resolve_left diff
    have cardU : U.card = D := by
      rw [← num,← volume g,← volume g Q]
      exact sum_congr rfl fun j _ => lenU j
    obtain ⟨R,mem,sub,sz,okR⟩ := single g m x sp test cardU okU i
      ((Nat.zero_le _).trans_lt lt)
    have eq (j : I) : size g (patch g U i R) j = size g U j := by
      by_cases e : j = i
      · subst j
        rw [size,part_self g _ i sub,sz]
      · rw [size,part_other g _ e sub]; rfl
    refine ⟨_,okR,?_,fun j => (eq j).trans (lenU j),?_⟩
    · intro j
      rw [eq]
      by_cases e : j = i
      · exact Or.inr (e.symm ▸ lt)
      · rw [part_other g _ e sub]
        exact grU j
    · intro j hj
      rw [eq]
      rcases mem_insert.mp hj with e|memJ
      · subst j
        rw [part_self g _ i sub]
        exact fun _ => mem
      · rw [part_other g _ (show j ≠ i from fun e => fresh (e ▸ memJ)) sub]
        exact doneU j memJ

end UMP.HI.Face.Stair
