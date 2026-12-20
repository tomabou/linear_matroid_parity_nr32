import UMP.HIUndoCuts
import UMP.HIPeelScan

/-!
# Reverse destinations of a retained tip

The positive cuts containing a tip form a chain. Find the smallest
cardinality among those cuts and read the unique cut of that size.
Only the chosen cut is expanded into an ordered list of names.
The bud lies outside it and occupies the first list position.
-/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Frozen Augment Peel Reverse

variable {F : Type} [Field F] {n r N j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {e : Node n r N × Node n r N}

def undoCut (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (x : Node n r N) : Finset (Node n r N) :=
  let U := (cuts s Z t j).filter fun H => x ∈ H
  if m : U.Nonempty then
    let size := U.inf' m Finset.card
    (U.filter fun H => H.card = size).biUnion id
  else ∅

def undoDest (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (e : Node n r N × Node n r N) : List (Node n r N) :=
  e.2 :: Peel.ordered wallID wallID_inj (undoCut s Z t j e.1)

theorem Contacts.undoCut_spec (a : Contacts h t j ps) (m : e ∈ keptPairs s Z t j) :
    let C := undoCut s Z t j e.1
    C ∈ cuts s Z t j ∧ e.1 ∈ C ∧ e.2 ∉ C ∧
      ∀ H ∈ cuts s Z t j, e.1 ∈ H → C ⊆ H := by
  let U := (cuts s Z t j).filter fun H => e.1 ∈ H
  have B := a.reduced_external_buds
  obtain ⟨D,d,cross⟩ := B.useful _ m
  have tip : e.1 ∈ D := by_contra fun no =>
    cross ⟨fun l => (no l).elim,B.bud_inside d m⟩
  have non : U.Nonempty := ⟨D,mem_filter.mpr ⟨d,tip⟩⟩
  obtain ⟨C,c,minimal⟩ := U.exists_min_image Finset.card non
  obtain ⟨mc,inside⟩ := mem_filter.mp c
  have least (H) (mh : H ∈ U) : C ⊆ H := by
    obtain ⟨cut,mem⟩ := mem_filter.mp mh
    rcases a.src.lam C mc H cut e.1 inside mem with sub|sub
    · exact sub
    · exact (eq_of_subset_of_card_le sub (minimal H mh)).symm.subset
  have size : U.inf' non Finset.card = C.card :=
    le_antisymm (Finset.inf'_le Finset.card c) (Finset.le_inf' non Finset.card minimal)
  have chosen : U.filter (fun H => H.card = C.card) = {C} := by
    ext H
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => (eq_of_subset_of_card_le (least H h.1) h.2.le).symm,
      fun eq => eq.symm ▸ ⟨c,rfl⟩⟩
  have read : undoCut s Z t j e.1 = C := by
    unfold undoCut
    rw [dite_eq_left non]
    change (U.filter (fun H => H.card = U.inf' non Finset.card)).biUnion id = C
    rw [size,chosen,singleton_biUnion,id_eq]
  rw [read]
  refine ⟨mc,inside,?_,fun H mh h => least H (mem_filter.mpr ⟨mh,h⟩)⟩
  intro bud
  exact cross ⟨fun _ => least D (mem_filter.mpr ⟨d,tip⟩) bud,fun _ => tip⟩

theorem Contacts.dest_nodup (a : Contacts h t j ps) (m : e ∈ keptPairs s Z t j) :
    (undoDest s Z t j e).Nodup := by
  unfold undoDest
  rw [List.nodup_cons,← List.mem_toFinset,Peel.ordered_set]
  refine ⟨(a.undoCut_spec m).2.2.1,?_⟩
  unfold Peel.ordered
  exact sort_nodup _ _

theorem Contacts.dest_mem (a : Contacts h t j ps) (m : e ∈ keptPairs s Z t j)
    (v : Node n r N) :
    v ∈ undoDest s Z t j e ↔ e.2 = v ∨ ∀ H ∈ cuts s Z t j, e.1 ∈ H → v ∈ H := by
  obtain ⟨mc,tip,_,least⟩ := a.undoCut_spec m
  unfold undoDest
  rw [List.mem_cons,← List.mem_toFinset,Peel.ordered_set,eq_comm (a := v) (b := e.2)]
  exact or_congr_right
    ⟨fun hv H mh h => least _ mh h hv,fun test => test _ mc tip⟩

end UMP.HI.PhaseLink.Reduced
