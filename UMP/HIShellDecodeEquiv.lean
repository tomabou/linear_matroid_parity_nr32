import UMP.HIShellDecodeTrial
import UMP.HIShellDecodeMatrix
import UMP.HIShellTrace

/-! # Two directions of the finite extension test, including source reuse -/
namespace UMP.HI.Face.Stair.Layout
open Finset Matrix Shell.Chain Sum
open scoped symmDiff
variable {I J K E F : Type} {n r a : ℕ} {L : I → ℕ} {m : Menu I n}
    [DecidableEq I] [Fintype I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Field F] {g : Fin n → I} {s t u : Selection n} {w v : Tape I n}
    {Z W Y : Finset (Fin r)} {B : Table I E F r} {x : I → Selection n → E}

section
variable [Zero E]

/-- An erased source would duplicate a row in the combined selection.
Thus only membership in the original singleton pool need be checked here. -/
theorem candidate_from_origin (ok : Genuine g L m) (fit : Fits g m w (s ∆ t))
    (q : J → Index L m) (src : K → Fin r) (inside : ∀ k, src k ∈ Z)
    (nz : (boundary B x g (size g (s ∆ t)) (Z \ W) (s ∆ t)).det ≠ 0)
    (test : ((residual (table B x L m) (used ok fit (Z \ W))).submatrix
      (choose q src) (choose q src)).det ≠ 0) :
    ∀ k, src k ∈ W := by
  have before : ((table B x L m).submatrix (used ok fit (Z \ W))
      (used ok fit (Z \ W))).det ≠ 0 := by rwa [physical_det]
  have joint := (det_union _ _ (choose q src) before).trans_ne (mul_ne_zero before test)
  unfold used at joint
  rw [combine_choice,← submatrix_submatrix,det_submatrix_equiv_self] at joint
  intro k
  by_contra bad
  let z : ↥(Z \ W) := ⟨src k,mem_sdiff.mpr ⟨inside k,bad⟩⟩
  have eq : inl z = (inr k : ↥(Z \ W) ⊕ K) := src_injective _ _ joint rfl
  contradiction

/-- A trial gives a successful physical minor with the requested index
types, without changing any selected addresses. -/
theorem trial_candidate (ok : Genuine g L m) (fit : Fits g m w (s ∆ t))
    (old : W ⊆ Z) (num : Fintype.card J = 2*a+1) (pair : Fintype.card K = 2)
    (nz : (boundary B x g (size g (s ∆ t)) (Z \ W) (s ∆ t)).det ≠ 0)
    (hit : Trial B g m x w Z a s t W u Y v) :
    ∃ (q : J → Index L m) (src : K → Fin r),
      (∀ k, src k ∈ W) ∧ W \ univ.image src = Y ∧
      ((residual (table B x L m) (used ok fit (Z \ W))).submatrix
        (choose q src) (choose q src)).det ≠ 0 := by
  let e := Fintype.equivOfCardEq (num.trans hit.new_slots.1.symm)
  let d := Fintype.equivOfCardEq (pair.trans hit.new_slots.2.symm)
  have yes := hit
  obtain ⟨sub,two,next,kept,inc,cost,_⟩ := yes
  let q := advanceIndex ok next (size g (s ∆ t)) ∘ e
  let src := (Subtype.val : ↥(W \ Y) → Fin r) ∘ d
  refine ⟨q,src,fun k => (mem_sdiff.mp (d k).property).1,?_,?_⟩
  · have eq : univ.image src = W \ Y := by
      ext z
      rw [mem_image]
      constructor
      · rintro ⟨k,_,rfl⟩
        exact (d k).property
      · intro hz
        obtain ⟨k,hk⟩ := d.surjective ⟨z,hz⟩
        exact ⟨k,mem_univ _,congrArg Subtype.val hk⟩
    rw [eq,Finset.sdiff_sdiff_eq_self sub]
  · rw [append_reindex ok next _ q src e d (fun _ => rfl) (fun _ => rfl),
      ← submatrix_submatrix,det_submatrix_equiv_self]
    exact (finite_trial B x ok fit next old sub two kept inc cost nz).mpr hit

end
theorem candidate_iff [AddCommGroup E] [Module F E] (ok : Genuine g L m)
    (nd : ∀ i j, (m i j).Nodup) (law : Law B) (fit : Fits g m w (s ∆ t))
    (old : W ⊆ Z) (num : Fintype.card J = 2*a+1) (pair : Fintype.card K = 2)
    (nz : (boundary B x g (size g (s ∆ t)) (Z \ W) (s ∆ t)).det ≠ 0) :
    (∃ (q : J → Index L m) (src : K → Fin r), (∀ k, src k ∈ Z) ∧
      ((residual (table B x L m) (used ok fit (Z \ W))).submatrix
        (choose q src) (choose q src)).det ≠ 0) ↔ ∃ u Y v, Trial B g m x w Z a s t W u Y v := by
  constructor
  · rintro ⟨q,src,inside,test⟩
    have mem := candidate_from_origin ok fit q src inside nz test
    exact ⟨_,_,_,(candidate_trial ok nd law fit old q src num pair mem nz test).1⟩
  · rintro ⟨u,Y,v,yes⟩
    obtain ⟨q,src,mem,_,test⟩ := trial_candidate ok fit old num pair nz yes
    exact ⟨q,src,fun k => old (mem k),test⟩

end UMP.HI.Face.Stair.Layout
