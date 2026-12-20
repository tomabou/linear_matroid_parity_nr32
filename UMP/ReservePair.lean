import UMP.Reserve

/-!
# Replacing a pair through its two sheared columns

The first column can change by any vector in a retained subspace.
The second one only needs to escape the other columns together with
that first column. This gives a rank test for choosing a representative.
-/

namespace UMP.Reserve
open Module Submodule Cover Augment Finset

variable {F : Type} [Field F] {r n : ℕ} {s t : Selection n}
    {A : PairMatrix F r n} {j : Fin n}

def lower (A : PairMatrix F r n) (q : Fin n → Bool × F) (j : Fin n) :=
  col A (j,(q j).1) + (q j).2 • col A (j,!(q j).1)

def upper (A : PairMatrix F r n) (q : Fin n → Bool × F) (j : Fin n) :=
  col A (j,!(q j).1)

def stage (A : PairMatrix F r n) (q : Fin n → Bool × F) (t : Selection n)
    (j : Fin n) := space A t ⊔ Submodule.span F {lower A q j}

theorem col_mem (A : PairMatrix F r n) {t : Selection n} {j : Fin n}
    (hj : j ∈ t) (b : Bool) : col A (j,b) ∈ space A t :=
  subset_span ⟨(⟨j,hj⟩,b),rfl⟩

theorem paired (A : PairMatrix F r n) (q : Fin n → Bool × F)
    (t : Selection n) (j : Fin n) :
    space A (insert j t) = stage A q t j ⊔ Submodule.span F {upper A q j} := by
  apply le_antisymm
  · let U := stage A q t j ⊔ Submodule.span F {upper A q j}
    have hl : lower A q j ∈ U := mem_sup_left (mem_sup_right (mem_span_singleton_self _))
    have hu : upper A q j ∈ U := mem_sup_right (mem_span_singleton_self _)
    have hm : col A (j,(q j).1) ∈ U := by
      have hw := U.sub_mem hl (U.smul_mem (q j).2 hu)
      simpa only [lower,upper,add_sub_cancel_right] using hw
    apply span_le.mpr
    rintro _ ⟨⟨⟨i,hi⟩,b⟩,rfl⟩
    rcases mem_insert.mp hi with rfl|hi
    · by_cases hb : b = (q i).1
      · subst b; exact hm
      · have he : b = !(q i).1 := by cases b <;> cases hh : (q i).1 <;> simp_all
        subst b
        exact hu
    · exact mem_sup_left (mem_sup_left (col_mem A hi b))
  · have hj : j ∈ insert j t := mem_insert_self _ _
    refine sup_le (sup_le (space_mono A (subset_insert _ _)) ?_) ?_
    · rw [span_singleton_le_iff_mem]
      exact Submodule.add_mem _ (col_mem A hj _) (Submodule.smul_mem _ _ (col_mem A hj _))
    · rw [span_singleton_le_iff_mem]
      exact col_mem A hj _

theorem plus_one (U : Submodule F (Fin r → F)) (x : Fin r → F) :
    finrank F ↥(U ⊔ Submodule.span F {x}) ≤ finrank F U + 1 := by
  by_cases hx : x = 0
  · subst x; rw [span_zero_singleton, sup_bot_eq]; omega
  have he := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span F {x})
  rw [finrank_span_singleton hx] at he
  omega

theorem plus_strict {U : Submodule F (Fin r → F)} {x : Fin r → F}
    (hx : x ∉ U) : finrank F U < finrank F ↥(U ⊔ Submodule.span F {x}) :=
  Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne le_sup_left (fun e =>
      hx (e.symm ▸ (show x ∈ U ⊔ Submodule.span F {x} from
        mem_sup_right (mem_span_singleton_self x)))))

theorem stage_rank (q : Fin n → Bool × F) (hj : j ∉ t)
    (hi : Independent A (insert j t)) :
    finrank F (stage A q t j) = 2*t.card+1 ∧ upper A q j ∉ stage A q t j := by
  have hr := space_rank hi
  rw [card_insert_of_notMem hj,paired A q t j] at hr
  have hs : finrank F (stage A q t j) ≤ 2*t.card+1 := by
    rw [← space_rank (hi.subset (subset_insert j t))]
    exact plus_one _ _
  have hh := plus_one (stage A q t j) (upper A q j)
  refine ⟨by omega,fun h => ?_⟩
  rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h)] at hr
  omega

theorem swap {i : Fin n} (q : Fin n → Bool × F) (hj : j ∉ t)
    (hi : Independent A (insert j t)) (he : lower A q i - lower A q j ∈ space A t)
    (hu : upper A q i ∉ stage A q t j) :
    i ∉ t ∧ Independent A (insert i t) := by
  have hout : i ∉ t := fun h => hu (mem_sup_left (col_mem A h _))
  have hl : stage A q t j ≤ stage A q t i := by
    refine sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr ?_)
    have h1 : lower A q i ∈ stage A q t i := mem_sup_right (mem_span_singleton_self _)
    have h2 := (stage A q t i).sub_mem h1 (mem_sup_left he)
    simpa only [sub_sub_cancel] using h2
  have hr := plus_strict hu
  rw [(stage_rank q hj hi).1] at hr
  have hk := hr.trans_le (Submodule.finrank_mono (sup_le_sup_right hl _))
  rw [← paired] at hk
  refine ⟨hout,?_⟩
  rw [Independent,linearIndependent_iff_card_le_finrank_span,
    Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,card_insert_of_notMem hout]
  change (t.card+1)*2 ≤ finrank F (space A (insert i t))
  omega

end UMP.Reserve
