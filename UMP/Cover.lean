import UMP.Problem
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Upper bounds from a subspace meeting each pair

A pair hits a subspace if a nontrivial combination of its two columns
lies in that subspace. For an independent selection, one such vector
from each pair gives an independent family in the subspace. A particularly
useful subspace is spanned by one designated endpoint per selected pair.
-/

namespace UMP.Cover
open Finset Module Submodule

variable {F : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n}
    {s t : Selection n} {U : Submodule F (Fin r → F)}

def Hits (A : PairMatrix F r n) (U : Submodule F (Fin r → F)) (j : Fin n) : Prop :=
  ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧
    (a • (fun i => A i (j,false)) + b • (fun i => A i (j,true))) ∈ U

theorem independent_combinations (ht : Independent A t) (a b : ↥t → F)
    (hn : ∀ j, a j ≠ 0 ∨ b j ≠ 0) :
    LinearIndependent F (fun j : ↥t =>
      a j • columns A t (j,false) + b j • columns A t (j,true)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g he
  let w : ↥t × Bool → F := fun j => if j.2 then g j.1 * b j.1 else g j.1 * a j.1
  have hw : ∑ j, w j • columns A t j = 0 := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) he
    simp only [Fintype.sum_bool,w,ite_true,Bool.false_eq_true,ite_false,smul_add,smul_smul]
    exact add_comm _ _
  have hz := Fintype.linearIndependent_iff.mp ht w hw
  intro j
  rcases hn j with h | h
  · exact (mul_eq_zero.mp (show g j * a j = 0 from hz (j,false))).resolve_right h
  · exact (mul_eq_zero.mp (show g j * b j = 0 from hz (j,true))).resolve_right h

theorem bound (ht : Independent A t) (hit : ∀ j ∈ t, Hits A U j) :
    t.card ≤ finrank F U := by
  have hx (j : ↥t) := hit j.val j.property
  unfold Hits at hx
  choose a b h using hx
  let v : ↥t → U := fun j =>
    ⟨a j • columns A t (j,false) + b j • columns A t (j,true),(h j).2⟩
  have hi : LinearIndependent F v :=
    LinearIndependent.of_comp U.subtype (independent_combinations ht a b (fun j => (h j).1))
  simpa using hi.fintype_card_le_finrank

theorem part_bound (ht : Independent A t) (hit : ∀ j ∈ s, Hits A U j) :
    (t ∩ s).card ≤ finrank F U :=
  bound (ht.subset inter_subset_left) (fun j hj => hit j (mem_inter.mp hj).2)

def guard (A : PairMatrix F r n) (s : Selection n) (side : Fin n → Bool) :=
  Submodule.span F (Set.range fun j : ↥s => fun i => A i (j.val,side j.val))

theorem guard_hits (A : PairMatrix F r n) (side : Fin n → Bool) {j : Fin n} (hj : j ∈ s) :
    Hits A (guard A s side) j := by
  have hm : (fun i => A i (j, side j)) ∈ guard A s side :=
    subset_span (Set.mem_range_self (f := fun x : ↥s => fun i => A i (x.val,side x.val)) ⟨j,hj⟩)
  cases he : side j with
  | false =>
    refine ⟨1,0, Or.inl one_ne_zero, ?_⟩
    simpa [he] using hm
  | true =>
    refine ⟨0,1, Or.inr one_ne_zero, ?_⟩
    simpa [he] using hm

theorem guard_rank (hs : Independent A s) (side : Fin n → Bool) :
    finrank F (guard A s side) = s.card := by
  let f : ↥s → ↥s × Bool := fun j => (j,side j.val)
  have hi := LinearIndependent.comp hs f (show Function.Injective f from
    fun _ _ eq => congrArg Prod.fst eq)
  have h := finrank_span_eq_card hi
  rw [Fintype.card_coe] at h
  exact h

theorem guard_optimal (hs : Independent A s) (side : Fin n → Bool)
    (hh : ∀ j ∉ s, Hits A (guard A s side) j) : Optimal A s := by
  refine ⟨hs,fun t ht => ?_⟩
  rw [← guard_rank hs side]
  apply bound ht
  intro j _
  by_cases hj : j ∈ s
  · exact guard_hits A side hj
  · exact hh j hj

end UMP.Cover
