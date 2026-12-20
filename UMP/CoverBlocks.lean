import UMP.CoverTest
import UMP.CoverMixed

/-!
# Checking mixed cover certificates using a numerical dictionary

A certificate gives a set of guarded rows and finitely many other row
sets. Each input pair either loses a dimension when the guarded rows
are masked, or has all its remaining entries in a common row set. A
separate upper bound rounds down the size of each block before summing.
-/

namespace UMP.Cover.Blocks
open Augment Dictionary Module Submodule Finset

variable {F ι : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n}
    {s : Selection n} {Z : Finset (Fin r)}

abbrev Rows (s : Selection n) (Z : Finset (Fin r)) := Finset (Index s Z)

noncomputable def spanRows (h : Completed A s Z) (R : Rows s Z) :=
  Submodule.span F (Set.range fun i : ↥R => h.basis i.val)

theorem rank_rows (h : Completed A s Z) (R : Rows s Z) :
    finrank F (spanRows h R) = R.card := by
  have g := h.basis.linearIndependent.comp (fun i : ↥R => i.val) Subtype.val_injective
  have hr := finrank_span_eq_card g
  rw [Fintype.card_coe] at hr
  exact hr

theorem mem_rows (h : Completed A s Z) (R : Rows s Z) {i : Index s Z} (hi : i ∈ R) :
    h.basis i ∈ spanRows h R := subset_span ⟨⟨i,hi⟩,rfl⟩

theorem mem_of_support (h : Completed A s Z) (R : Rows s Z) {v : Fin r → F}
    (hc : ∀ i ∉ R, h.basis.equivFun v i = 0) : v ∈ spanRows h R := by
  rw [← h.basis.sum_repr v]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ R
  · exact Submodule.smul_mem _ _ (mem_rows h R hi)
  · have h0 := hc i hi
    rw [Basis.equivFun_apply] at h0
    rw [h0,zero_smul]
    exact Submodule.zero_mem _

theorem mem_block (h : Completed A s Z) (R B : Rows s Z) (j : Fin n × Bool)
    (hc : ∀ i ∉ R, i ∉ B → fundamental h i j = 0) :
    (fun x => A x j) ∈ spanRows h B ⊔ spanRows h R := by
  have hs : spanRows h (R ∪ B) ≤ spanRows h B ⊔ spanRows h R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases mem_union.mp i.property with h'|h'
    · exact mem_sup_right (mem_rows h R h')
    · exact mem_sup_left (mem_rows h B h')
  apply hs
  apply mem_of_support
  intro i hi
  exact hc i (fun e => hi (mem_union_left _ e)) (fun e => hi (mem_union_right _ e))

def order (s : Selection n) (Z : Finset (Fin r)) : List (Index s Z) :=
  ((s.attach.sort (· ≤ ·)).map fun i => Sum.inl (i,false)) ++
  ((s.attach.sort (· ≤ ·)).map fun i => Sum.inl (i,true)) ++
  ((Z.attach.sort (· ≤ ·)).map Sum.inr)

theorem order_full (x : Index s Z) : x ∈ order s Z := by
  rcases x with ⟨i,b⟩|z
  · cases b <;> simp [order]
  · simp [order]

variable (M : Matrix (Index s Z) (Fin n × Bool) F)

def masked (R : Rows s Z) (j : Fin n) (b : Bool) (i : Index s Z) :=
  if i ∈ R then 0 else M i (j,b)

variable [DecidableEq F]

def hit (R : Rows s Z) (j : Fin n) :=
  (Root.scan (order s Z) (masked M R j false) (masked M R j true) id).isNone

theorem hit_sound (h : Completed A s Z) (R : Rows s Z) (j : Fin n)
    (ok : hit (fundamental h) R j) : Hits A (spanRows h R) j := by
  let u := masked (fundamental h) R j false
  let v := masked (fundamental h) R j true
  have hs := Root.scan_spec (order s Z) order_full u v id
  have eq : Root.scan (order s Z) u v id = none := Option.isNone_iff_eq_none.mp ok
  rw [eq] at hs
  have hn (x y) (hc : Root.Cross u v x y) : False := by
    refine hs ⟨x,y,hc,?_⟩
    intro ex
    change x = y at ex
    subst y
    exact hc rfl
  obtain ⟨a,b,hab,ha⟩ := (dependent_iff u v).mpr hn
  refine ⟨a,b,hab,mem_of_support h R ?_⟩
  intro i hi
  simpa only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    u,v,masked,ite_eq_right hi,fundamental,Matrix.of_apply] using ha i

def fits (R B : Rows s Z) (j : Fin n) :=
  (order s Z).all fun i => decide (i ∈ R ∨ i ∈ B ∨ (M i (j,false) = 0 ∧ M i (j,true) = 0))

theorem fits_sound (h : Completed A s Z) (R B : Rows s Z) (j : Fin n)
    (ok : fits (fundamental h) R B j) (b : Bool) :
    (fun x => A x (j,b)) ∈ spanRows h B ⊔ spanRows h R := by
  apply mem_block
  intro i hi hb
  have he := of_decide_eq_true (List.all_eq_true.mp ok i (order_full i))
  have hz := (he.resolve_left hi).resolve_left hb
  cases b
  · exact hz.1
  · exact hz.2

def check (R : Rows s Z) (B : ι → Rows s Z) (I : Finset ι) : Bool :=
  decide (R.card + (∑ i ∈ I, (B i).card / 2) ≤ s.card) &&
    (List.finRange n).all fun j => hit M R j || decide (∃ i ∈ I, fits M R (B i) j = true)

theorem optimal (h : Completed A s Z) (R : Rows s Z) (B : ι → Rows s Z) (I : Finset ι)
    (ok : check (fundamental h) R B I) : Optimal A s := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true,List.mem_finRange,forall_true_left] at ok
  have hc (j) : Hits A (spanRows h R) j ∨ ∃ i ∈ I, ∀ b : Bool,
      (fun x => A x (j,b)) ∈ spanRows h (B i) ⊔ spanRows h R := by
    rcases ok.2 j with hit'|⟨i,hi,hfit⟩
    · exact Or.inl (hit_sound h R j hit')
    · exact Or.inr ⟨i,hi,fits_sound h R (B i) j hfit⟩
  refine ⟨h.independent,fun t ht => ?_⟩
  have hb := blocks_bound (spanRows h R) (fun i => spanRows h (B i)) I hc ht
  simp only [rank_rows] at hb
  exact hb.trans ok.1

end UMP.Cover.Blocks
