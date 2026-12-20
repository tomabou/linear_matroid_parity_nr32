import UMP.HIContactCycle

/-!
# How a minimal obstruction can meet a positive cut

If a circuit meets both sides, each matching has its unique crossing on
the circuit. In particular a cut with a forced crossing cannot split it.
-/

namespace UMP.Frozen.Selection
open Finset

variable {V ι F : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V] [Field F]
  {L : Selection V ι} {A : V → V → F} {σ τ : Equiv.Perm ι} {U : Finset ι}
  {H : Finset V} {D : Chart V}

def Uniform (L : Selection V ι) (σ : Equiv.Perm ι) (U : Finset ι) (H : Finset V) :=
  ∀ i ∈ U, ∀ j ∈ U, L.row (σ i) ∈ H ↔ L.col j ∈ H

theorem Circuit.same_side (c : L.Circuit A σ τ U) (nz : L.term A τ ≠ 0)
    (hs : ∀ i ∈ U, ¬ Cross H (L.edge σ i))
    (ht : ∀ i ∈ U, ¬ Cross H (L.edge τ i)) :
    L.Uniform σ U H := by
  classical
  intro i hi j hj
  let W := U.filter fun z => L.col z ∈ H ↔ L.col j ∈ H
  have hjW : j ∈ W := mem_filter.mpr ⟨hj,Iff.rfl⟩
  have all : W = U := by
    apply c.minimal W (filter_subset _ _) ⟨_,hjW⟩
    intro v hv
    obtain ⟨hu,eq⟩ := mem_filter.mp hv
    obtain ⟨w,hw,hwv⟩ := c.inside v hu
    have ca : L.row (τ v) ∈ H ↔ L.col v ∈ H := not_not.mp (ht v hu)
    have cb : L.row (σ w) ∈ H ↔ L.col w ∈ H := not_not.mp (hs w hw)
    rw [hwv] at ca
    refine ⟨w,mem_filter.mpr ⟨hw,cb.symm.trans (ca.trans eq)⟩,
      fun e => c.moves v hu (hwv.trans (congrArg σ e.symm)),?_⟩
    rw [← hwv]
    exact L.term_nonzero nz (e := L.edge τ v) (mem_image_of_mem _ (mem_univ _))
  have eq := (mem_filter.mp (show i ∈ W from all.symm ▸ hi)).2
  exact Iff.trans (not_not.mp (hs i hi)) eq

omit [DecidableEq ι] in
theorem common_edge {i : ι} (m : L.edge σ i ∈ L.edges τ) : τ i = σ i := by
  obtain ⟨j,_,he⟩ := mem_image.mp m
  have h : j = i := L.col_injective (congrArg Prod.snd he)
  subst j
  exact L.row_injective (congrArg Prod.fst he)

theorem Circuit.split (c : L.Circuit A σ τ U) (nz : L.term A τ ≠ 0)
    (hs : D.Tight (L.edges σ)) (ht : D.Tight (L.edges τ)) (hh : H ∈ D.cuts)
    (split : ¬ L.Uniform σ U H) :
    ∃ i ∈ U, ∃ j ∈ U, Cross H (L.edge σ i) ∧ Cross H (L.edge τ j) ∧
      L.edge σ i ∉ L.edges τ ∧ L.edge τ j ∉ L.edges σ := by
  obtain ⟨a,⟨ma,ca⟩,one⟩ := hs.unique_crossing hh
  obtain ⟨b,⟨mb,cb⟩,two⟩ := ht.unique_crossing hh
  obtain ⟨i,_,rfl⟩ := mem_image.mp ma
  obtain ⟨j,_,rfl⟩ := mem_image.mp mb
  have neq : L.edge σ i ≠ L.edge τ j := by
    intro eq
    have ei := common_edge (L := L) (σ := σ) (τ := τ) (i := i)
      (by rw [eq]; exact mem_image_of_mem _ (mem_univ _))
    apply split
    apply c.same_side nz
    · intro z hz cr
      have az := one _ ⟨mem_image_of_mem _ (mem_univ z),cr⟩
      exact c.moves i ((L.edge_inj σ az) ▸ hz) ei
    · intro z hz cr
      have bz := two _ ⟨mem_image_of_mem _ (mem_univ z),cr⟩
      have iz := L.col_injective (congrArg Prod.snd (bz.trans eq.symm))
      exact c.moves i (iz ▸ hz) ei
  have na : L.edge σ i ∉ L.edges τ := fun m => neq (two _ ⟨m,ca⟩)
  have nb : L.edge τ j ∉ L.edges σ := fun m => neq (one _ ⟨m,cb⟩).symm
  refine ⟨i,?_,j,?_,ca,cb,na,nb⟩
  · by_contra no
    exact na (mem_image.mpr ⟨i,mem_univ _,Prod.ext (congrArg L.row (c.fixed _ no)) rfl⟩)
  · by_contra no
    exact nb (mem_image.mpr ⟨j,mem_univ _,Prod.ext (congrArg L.row (c.fixed _ no).symm) rfl⟩)

end UMP.Frozen.Selection
