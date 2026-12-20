import UMP.WallStream
import UMP.HIWallRebuild
import UMP.HIWallSplice

/-! # Paying for the actual direct-pair and child order

An empty child is allowed. Footprints may therefore be repeated. Distinct
owners, rather than distinct footprints, are used by the algorithm. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream
open Dictionary Config Cover Finset Augment Peel Reverse
set_option synthInstance.maxSize 2048
variable {F : Type} [Field F] {n r N j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N}

abbrev Owner (n r N : ℕ) := Fin n ⊕ Wall n r N

def foot : Owner n r N → UMP.Selection n
  | .inl i => {i}
  | .inr K => localSupport univ K

def owners (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) : List (Owner n r N) :=
  let kids := wallKids s Z t j H
  ((directPart (localSupport univ H) kids).sort (· ≤ ·)).map Sum.inl ++
    (scheduleWalls kids).map Sum.inr

variable {u v : Owner n r N} {i : Fin n}

omit [Field F] in
theorem owners_nd : (owners s Z t j H).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.Nodup.map Sum.inl_injective ((directPart (localSupport univ H) (wallKids s Z t j H)).sort_nodup (· ≤ ·)),
    List.Nodup.map Sum.inr_injective (schedule_spec _).2.1,?_⟩
  intro x m y l eq
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp l
  cases eq

omit [Field F] in
@[simp] theorem direct :
    Sum.inl i ∈ owners s Z t j H ↔
      i ∈ localSupport univ H ∧ ∀ K : ↥(wallKids s Z t j H), i ∉ localSupport univ K.val := by
  simp [owners,directPart_iff]

omit [Field F] in
@[simp] theorem child :
    Sum.inr C ∈ owners s Z t j H ↔ C ∈ wallKids s Z t j H := by
  have eq : C ∈ scheduleWalls (wallKids s Z t j H) ↔ C ∈ wallKids s Z t j H := by
    rw [← List.mem_toFinset,(schedule_spec _).1]
  simp [owners,eq]

omit [Field F] in
theorem located (m : u ∈ owners s Z t j H) (mi : i ∈ foot u) :
    i ∈ localSupport univ H := by
  cases u with
  | inl a =>
    rw [foot,mem_singleton] at mi
    exact mi.symm ▸ (direct.mp m).1
  | inr K => exact localSupport_mono _ (kid_data ⟨K,child.mp m⟩).2.1 mi

theorem in_child (src : Source h t j ps)
    (m : u ∈ owners s Z t j H) (mi : i ∈ foot u)
    (k : ↥(wallKids s Z t j H)) (mk : i ∈ localSupport univ k.val) :
    u = .inr k.val := by
  cases u with
  | inl a =>
    rw [foot,mem_singleton] at mi
    subst i
    exact False.elim ((direct.mp m).2 k mk)
  | inr K =>
    have eq : (⟨K,child.mp m⟩ : ↥(wallKids s Z t j H)) = k := by
      by_contra ne
      exact disjoint_left.mp (src.kid_real_disjoint ne) mi mk
    exact congrArg (fun a : ↥(wallKids s Z t j H) => Sum.inr a.val) eq

theorem owner_unique (src : Source h t j ps)
    (m : u ∈ owners s Z t j H) (l : v ∈ owners s Z t j H)
    (mi : i ∈ foot u) (li : i ∈ foot v) : u = v := by
  cases v with
  | inr K => exact in_child src m mi ⟨K,child.mp l⟩ li
  | inl a =>
    cases u with
    | inr K => exact (in_child src l li ⟨K,child.mp m⟩ mi).symm
    | inl b =>
      rw [foot,mem_singleton] at mi li
      exact congrArg Sum.inl (mi.symm.trans li)

omit [Field F] in
theorem below_kid (mc : C ∈ cuts s Z t j) (lt : C ⊂ H) :
    ∃ k : ↥(wallKids s Z t j H), C ⊆ k.val := by
  let l := lowerWalls s Z t j H
  let D := l.filter fun J => C ⊆ J
  have small : C ∈ l := mem_filter.mpr ⟨mc,Finset.ssubset_iff_subset_ne.mp lt⟩
  have d : D.Nonempty := ⟨C,mem_filter.mpr ⟨small,Subset.rfl⟩⟩
  obtain ⟨X,mX,large⟩ := D.exists_max_image Finset.card d
  obtain ⟨mx,sx⟩ := mem_filter.mp mX
  exact ⟨⟨X,mem_filter.mpr ⟨mx,fun J mj y => eq_of_subset_of_card_le y
    (large J (mem_filter.mpr ⟨mj,sx.trans y⟩))⟩⟩,sx⟩

theorem separated (src : Source h t j ps) (cut : H ∈ cuts s Z t j)
    (m : u ∈ owners s Z t j H) (l : v ∈ owners s Z t j H) (diff : u ≠ v) :
    Apart s (wallCells s Z t j H) (foot u) (foot v) := by
  classical
  have own (u v) (m : u ∈ owners s Z t j H) (l : v ∈ owners s Z t j H) (ne : u ≠ v)
      (a b : Fin n) (ma : a ∈ foot u ∩ s) (mb : b ∈ foot v \ s) :
      (a,b) ∈ wallCells s Z t j H := by
    obtain ⟨ax,sa⟩ := mem_inter.mp ma
    obtain ⟨bx,sb⟩ := mem_sdiff.mp mb
    obtain ⟨_,d,md⟩ := mem_filter.mp (located m ax)
    obtain ⟨_,e,me⟩ := mem_filter.mp (located l bx)
    have ah := (src.real_complete cut a d).mp md
    have bh := (src.real_complete cut b e).mp me
    refine mem_filter.mpr ⟨mem_product.mpr ⟨sa,mem_sdiff.mpr ⟨mem_univ _,sb⟩⟩,
      cut,ah,bh,?_⟩
    intro J mj aj bj
    by_contra fail
    obtain ⟨k,sub⟩ := below_kid mj (H := H)
      ⟨(src.lam _ cut _ mj _ ah aj).resolve_left fail,fail⟩
    exact ne ((in_child src m ax k (mem_filter.mpr ⟨mem_univ _,false,sub aj⟩)).trans
      (in_child src l bx k (mem_filter.mpr ⟨mem_univ _,false,sub bj⟩)).symm)
  refine ⟨disjoint_left.mpr fun _ a b => diff (owner_unique src m l a b),?_⟩
  rintro ⟨a,b⟩ w
  rcases mem_union.mp w with left|right
  · exact own u v m l diff _ _ (mem_product.mp left).1 (mem_product.mp left).2
  · exact own v u l m diff.symm _ _ (mem_product.mp right).1 (mem_product.mp right).2

theorem order_separated (src : Source h t j ps) (cut : H ∈ cuts s Z t j) :
    ((owners s Z t j H).map foot).Pairwise (Apart s (wallCells s Z t j H)) :=
  List.pairwise_map.mpr (owners_nd.imp_of_mem fun {_ _} m l ne => separated src cut m l ne)

end UMP.HI.PhaseLink.Reduced.Static.Stream
