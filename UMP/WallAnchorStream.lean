import UMP.WallStreamComplete
import UMP.WallWidthWires

/-! # One shared anchor without overwriting the inherited link

We reserve a first entrance even for a child inheriting the anchor.
That entrance has the correct grade and side but a zero external value.
A numerical store to the same location as its private unit would lose
the unit. Test its wire tag before emitting the numerical descriptor.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream
open Dictionary Config Cover Finset Augment Peel Reverse Shell.Border Matrix
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Wall n r N} {prev : Cache n r N F} {p : Records.Pair n r N F}
    {a : Address n r N} {v : Records.Port n r N F}

def anchorSide (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (H : Wall n r N) :=
  !(setup s Z N).base (lookupTip s Z t j H)

def spokes (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) :=
  let b := anchorSide s Z t j H
  ((owners s Z t j H).flatMap fun u => positions s Z t j prev u b).filter
    fun w => decide ((read s Z t j H prev w).wire ≠ .anchor)

theorem mem_spokes :
    a ∈ spokes s Z t j H prev ↔
      (∃ u ∈ owners s Z t j H, a ∈ positions s Z t j prev u (anchorSide s Z t j H)) ∧
      (read s Z t j H prev a).wire ≠ .anchor := by
  simp only [spokes,List.mem_filter,List.mem_flatMap,decide_eq_true_eq]

theorem no_overwrite (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (m : a ∈ spokes s Z t j H prev) :
    (none,read s Z t j H prev a) ∉ Records.links s Z t j H prev :=
  fun w => (mem_spokes.mp m).2 ((Records.links_anchor c cut).mp w).2

theorem anchor_zero (eq : (read s Z t j H prev a).wire = .anchor) :
    (read s Z t j H prev a).value = 0 := by
  rcases a with ⟨i,d⟩ | ⟨K,_|⟨k,P⟩⟩
  · contradiction
  · by_cases m : lookupTip s Z t j H ∈ K
    · simp [read,Records.entrance,m]
    · simp [read,Records.entrance,m] at eq
  · contradiction

/-- Applies to any numerical rectangle. The proof also covers sums in
which several nonzero contributions cancel partially. -/
theorem spokes_complete (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (m : p ∈ Records.table s Z t j H prev)
    (which : v = p.enter ∨ v = p.exit) (M : Matrix (Node n r N) (Node n r N) F)
    (nz : (Records.anchor s Z t j H).value ⬝ᵥ (Cuts.alt M *ᵥ v.value) ≠ 0) :
    ∃ a ∈ spokes s Z t j H prev, group a = p.owner ∧ read s Z t j H prev a = v := by
  obtain ⟨x,_,first⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨sx,rest⟩ := mul_ne_zero_iff.mp first
  obtain ⟨y,_,term⟩ := exists_ne_zero_of_sum_ne_zero rest
  obtain ⟨entry,sy⟩ := mul_ne_zero_iff.mp term
  have different := Cuts.different entry
  have side : Cuts.side y = anchorSide s Z t j H := by
    rw [axis_side (s := s) (Z := Z) (a := lookupTip s Z t j H) sx] at different
    unfold anchorSide
    cases e : (setup s Z N).base (lookupTip s Z t j H) <;> cases f : Cuts.side y <;>
      simp_all only [Bool.not_true,Bool.not_false,ne_eq,not_true_eq_false]
  obtain ⟨mu,w,mw,e⟩ := address_of_port c cut valid m which sy side
  refine ⟨w,mem_spokes.mpr ⟨⟨_,mu,mw⟩,fun bad => ?_⟩,owned mw,e⟩
  exact sy (by rw [← e,anchor_zero bad]; rfl)

omit [Field F] in
theorem owner_volume (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (H : Wall n r N) :
    ((owners s Z t j H).map (fun u => (foot u).card)).sum =
      (Records.directIds s Z t j H).card + ∑ K ∈ wallKids s Z t j H, capacity K := by
  obtain ⟨eq,nd,_⟩ := schedule_spec (wallKids s Z t j H)
  simp only [owners,List.map_append,List.map_map,List.sum_append,Function.comp_def,foot,
    card_singleton,List.map_const',List.sum_replicate,smul_eq_mul,mul_one,Finset.length_sort]
  rw [← List.sum_toFinset _ nd,eq]
  rfl

theorem spokes_le [DecidableEq F] {k : ℕ} {T : Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    (c : Contacts h t j ps) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j ps H prev) :
    (spokes s Z t j H prev).length ≤ 5 * capacity H := by
  unfold spokes
  refine le_trans (List.length_filter_le _ _) ?_
  rw [List.length_flatMap,Records.capacity_split c H,← owner_volume,
    ← List.sum_toFinset _ owners_nd,← List.sum_toFinset _ owners_nd,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u m
  have lim := positions_fit c good bound hit cut valid (List.mem_toFinset.mp m)
  cases anchorSide s Z t j H
  · exact lim.2.trans (Nat.mul_le_mul_left _ (card_le_card sdiff_subset))
  · exact lim.1.trans (Nat.mul_le_mul_left _ (card_le_card inter_subset_left))

end UMP.HI.PhaseLink.Reduced.Static.Stream
