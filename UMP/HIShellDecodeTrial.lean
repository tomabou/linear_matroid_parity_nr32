import UMP.HIShellDecodeAppend

/-!
# From a successful physical extension to a trial

The proof does not assume that the new records form a prefix.
It extracts a valid endpoint, tape, singleton mask and the next
Schur table, including the entries outside the selected minor.
-/
namespace UMP.HI.Face.Stair.Layout
open Finset Matrix Shell.Chain Sum
open scoped symmDiff
variable {I J K E F : Type} {n r a : ℕ} {L : I → ℕ} {m : Menu I n}
    [DecidableEq I] [Fintype I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Field F] {g : Fin n → I} {P Q s t : Selection n} {w v : Tape I n}
    {Z W Y : Finset (Fin r)} {B : Table I E F r} {x : I → Selection n → E}

omit [Fintype I] [DecidableEq I] in
theorem src_injective (q : J → Index L m) (src : K → Fin r)
    {M : Matrix (Cell L m r) (Cell L m r) F}
    (test : (M.submatrix (choose q src) (choose q src)).det ≠ 0) :
    Function.Injective src := by
  intro i j e
  by_contra ne
  apply test
  apply Matrix.det_zero_of_row_eq (i := inr (inr i)) (j := inr (inr j)) (by simpa using ne)
  funext z
  simp [Shell.Chain.choose,e]

omit [Fintype I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem append_reindex (ok : Genuine g L m) (next : Fits g m v Q) (h : I → ℕ)
    (q : J → Index L m) (src : K → Fin r)
    (e : J ≃ Slots (gap h (size g Q))) (d : K ≃ ↥(W \ Y))
    (addr : ∀ j, advanceIndex ok next h (e j) = q j) (sing : ∀ k, (d k).val = src k) :
    choose q src = append ok next h (W \ Y) ∘ (e.sumCongr (e.sumCongr d)) := by
  funext z
  rcases z with j|(j|k)
  · exact congrArg inl (addr j).symm
  · exact congrArg (fun p => inr (inl p)) (addr j).symm
  · exact congrArg (fun b => inr (inr b)) (sing k).symm

variable [AddCommGroup E] [Module F E]

/-- Use the determinant on the union before invoking prefix recovery. -/
theorem cumulative_success (ok : Genuine g L m) (law : Law B)
    (fit : Fits g m w P) (q : J → Index L m) (src : K → Fin r)
    (nz : (boundary B x g (size g P) (Z \ W) P).det ≠ 0)
    (test : ((residual (table B x L m) (used ok fit (Z \ W))).submatrix
      (choose q src) (choose q src)).det ≠ 0) :
    Prefix (fun j => (collect ok fit q j).1) (fun j => offset (collect ok fit q j)) ∧
      Terminal (collect ok fit q) := by
  have before : ((table B x L m).submatrix (used ok fit (Z \ W))
      (used ok fit (Z \ W))).det ≠ 0 := by rwa [physical_det]
  have joint := (det_union _ _ (choose q src) before).trans_ne (mul_ne_zero before test)
  unfold used at joint
  rw [combine_choice,← submatrix_submatrix,det_submatrix_equiv_self] at joint
  obtain ⟨pre,last⟩ := successful_records ok law (collect ok fit q) _ joint
  exact ⟨pre,fun j h => (last j h).1⟩

/-- Success on any ordering of 2*a+1 record pairs and two still
available singletons. The returned tape and solution are explicit. -/
theorem candidate_trial (ok : Genuine g L m) (nd : ∀ i j, (m i j).Nodup)
    (law : Law B) (fit : Fits g m w (s ∆ t)) (old : W ⊆ Z)
    (q : J → Index L m) (src : K → Fin r)
    (num : Fintype.card J = 2*a+1) (pair : Fintype.card K = 2) (mem : ∀ k, src k ∈ W)
    (nz : (boundary B x g (size g (s ∆ t)) (Z \ W) (s ∆ t)).det ≠ 0)
    (test : ((residual (table B x L m) (used ok fit (Z \ W))).submatrix
      (choose q src) (choose q src)).det ≠ 0) :
    let u := s ∆ decodeSupport (collect ok fit q)
    let Y := W \ univ.image src
    let v := decodeTape (collect ok fit q)
    Trial B g m x w Z a s t W u Y v ∧
      ∃ next : Fits g m v (s ∆ u),
        residual (residual (table B x L m) (used ok fit (Z \ W))) (choose q src) =
        residual (table B x L m) (used ok next (Z \ Y)) := by
  intro u Y v
  obtain ⟨pre,term⟩ := cumulative_success ok law fit q src nz test
  have cancel : s ∆ u = decodeSupport (collect ok fit q) := symmDiff_symmDiff_cancel_left _ _
  have next : Fits g m v (s ∆ u) := by
    rw [cancel]
    exact decode_fits _ ok pre term
  have len (i : I) : size g (s ∆ u) i = depthOf (collect ok fit q) i := by
    rw [cancel]
    exact (decode_parts _ ok pre term i).2
  have inc := decode_monotone ok fit q pre len
  have kept := decode_keeps ok fit q pre
  obtain ⟨e,addr⟩ := decode_append ok fit q nd pre len next rfl
  obtain ⟨sub,d,sing⟩ := decode_sources src mem (src_injective q src test)
  have cost : added g (s ∆ t) (s ∆ u) = 2*a+1 := by
    have eq := (Fintype.card_congr e).symm.trans num
    simp only [Slots,Fintype.card_sigma,Fintype.card_fin] at eq
    exact eq
  have two : (W \ Y).card = 2 := by
    simpa only [Fintype.card_coe] using (Fintype.card_congr d).symm.trans pair
  let E' := e.sumCongr (e.sumCongr d)
  have eq := append_reindex ok next (size g (s ∆ t)) q src e d addr sing
  constructor
  · apply (finite_trial B x ok fit next old sub two kept inc cost nz).mp
    rwa [eq,← submatrix_submatrix,det_submatrix_equiv_self] at test
  · refine ⟨next,?_⟩
    have before : ((table B x L m).submatrix (used ok fit (Z \ W))
        (used ok fit (Z \ W))).det ≠ 0 := by rwa [physical_det]
    apply residual_join _ _ _ _ (((Equiv.refl _).sumCongr E').trans (together inc old sub))
      _ before test
    have h := fixed ok fit next inc old sub kept
    funext z
    rcases z with i|j
    · exact congrFun h (inl i)
    · rw [eq]
      exact congrFun h (inr (E' j))

end UMP.HI.Face.Stair.Layout
