import UMP.HIWallTestTree

/-!
# Reassembling a single parent support after simultaneous child replacement

The real pairs owned directly by the parent never move. A changed child
can contain names absent from the old support. Its whole selected set is
inserted once. The cardinality calculation also works on either side or
any other fixed subset of real pairs.
-/
namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Finset (Node n r N)} {Q : ↥(wallKids s Z t j H) → UMP.Selection n}

def directPart (P : UMP.Selection n) (K : Finset (Finset (Node n r N))) :=
  P \ univ.biUnion (fun i : ↥K => localSupport P i.val)

def splice (P : UMP.Selection n) (Q : ↥(wallKids s Z t j H) → UMP.Selection n) :=
  directPart P (wallKids s Z t j H) ∪ univ.biUnion Q

theorem directPart_iff {K : Finset (Finset (Node n r N))} {x : Fin n} :
    x ∈ directPart P K ↔ x ∈ P ∧ ∀ i : ↥K, x ∉ localSupport univ i.val := by
  rw [directPart,mem_sdiff]
  refine and_congr_right fun hx => ?_
  simp [localSupport,hx]

omit [Field F] in
theorem splice_sub (subP : P ⊆ localSupport univ H)
    (subQ : ∀ i, Q i ⊆ localSupport univ i.val) : splice P Q ⊆ localSupport univ H := by
  intro x m
  rcases mem_union.mp m with d|k
  · exact subP (directPart_iff.mp d).1
  · obtain ⟨i,_,a⟩ := mem_biUnion.mp k
    obtain ⟨u,b,mb⟩ := mem_filter.mp (subQ i a)
    exact mem_filter.mpr ⟨u,b,(kid_data i).2.1 mb⟩

theorem Source.kid_real_disjoint (src : Source h t j ps)
    {i k : ↥(wallKids s Z t j H)} (ne : i ≠ k) :
    Disjoint (localSupport univ i.val) (localSupport univ k.val) := by
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨_,d,md⟩ := mem_filter.mp a
  obtain ⟨_,e,me⟩ := mem_filter.mp b
  exact disjoint_left.mp (src.kid_disjoint i k ne)
    ((src.real_complete (kid_data i).1 x d).mp md)
    ((src.real_complete (kid_data k).1 x e).mp me)

theorem Source.splice_local (src : Source h t j ps) (P : UMP.Selection n)
    (subQ : ∀ i, Q i ⊆ localSupport univ i.val) (i : ↥(wallKids s Z t j H)) :
    localSupport (splice P Q) i.val = Q i := by
  ext x
  constructor
  · intro m
    obtain ⟨w,a⟩ := mem_filter.mp m
    have inI : x ∈ localSupport univ i.val := mem_filter.mpr ⟨mem_univ _,a⟩
    rcases mem_union.mp w with d|k
    · exact ((directPart_iff.mp d).2 i inI).elim
    · obtain ⟨u,_,mu⟩ := mem_biUnion.mp k
      have eq : u = i := by_contra fun ne =>
        disjoint_left.mp (src.kid_real_disjoint ne) (subQ u mu) inI
      exact eq ▸ mu
  · intro m
    exact mem_filter.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,m⟩),
      (mem_filter.mp (subQ i m)).2⟩

omit [Field F] in
theorem splice_direct (P : UMP.Selection n)
    (subQ : ∀ i, Q i ⊆ localSupport univ i.val) :
    directPart (splice P Q) (wallKids s Z t j H) = directPart P (wallKids s Z t j H) := by
  ext x
  rw [directPart_iff,directPart_iff]
  apply and_congr_left
  intro out
  constructor
  · intro m
    rcases mem_union.mp m with d|k
    · exact (directPart_iff.mp d).1
    · obtain ⟨i,_,mi⟩ := mem_biUnion.mp k
      exact (out i (subQ i mi)).elim
  · intro m
    exact mem_union_left _ (directPart_iff.mpr ⟨m,out⟩)

theorem splice_self (P : UMP.Selection n) (K : Finset (Finset (Node n r N))) :
    directPart P K ∪ univ.biUnion (fun i : ↥K => localSupport P i.val) = P := by
  apply sdiff_union_of_subset
  intro x m
  obtain ⟨i,_,mi⟩ := mem_biUnion.mp m
  exact (mem_filter.mp mi).1

theorem Source.splice_count (src : Source h t j ps) (P : UMP.Selection n)
    (subQ : ∀ i, Q i ⊆ localSupport univ i.val) (X : UMP.Selection n) :
    (splice P Q ∩ X).card =
      (directPart P (wallKids s Z t j H) ∩ X).card + ∑ i, (Q i ∩ X).card := by
  have dis : Disjoint (directPart P (wallKids s Z t j H)) (univ.biUnion Q) := by
    rw [disjoint_biUnion_right]
    intro i _
    exact disjoint_left.mpr fun _ a b => (directPart_iff.mp a).2 i (subQ i b)
  rw [splice,union_inter_distrib_right,
    card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left),biUnion_inter]
  congr 1
  apply card_biUnion
  intro i _ k _ ne
  exact (src.kid_real_disjoint ne).mono
    (Subset.trans inter_subset_left (subQ i)) (Subset.trans inter_subset_left (subQ k))

theorem Source.splice_count_eq (src : Source h t j ps)
    (subQ : ∀ i, Q i ⊆ localSupport univ i.val) (X : UMP.Selection n)
    (same : ∀ i, (localSupport P i.val ∩ X).card = (Q i ∩ X).card) :
    (P ∩ X).card = (splice P Q ∩ X).card := by
  have old := src.splice_count (Q := fun i : ↥(wallKids s Z t j H) => localSupport P i.val)
    P (fun _ => filter_subset_filter _ (subset_univ _)) X
  rw [splice,splice_self] at old
  rw [old,src.splice_count P subQ X]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => same i)

theorem Source.splice_card (src : Source h t j ps)
    (subQ : ∀ i, Q i ⊆ localSupport univ i.val)
    (len : ∀ i, (localSupport P i.val).card = (Q i).card) :
    P.card = (splice P Q).card := by
  simpa only [inter_univ] using src.splice_count_eq (P := P) subQ univ
    (fun i => by simpa only [inter_univ] using len i)

theorem Source.splice_inter (src : Source h t j ps)
    (subQ : ∀ i, Q i ⊆ localSupport univ i.val)
    (eq : ∀ i, (localSupport P i.val ∩ s).card = (Q i ∩ s).card) :
    (P ∩ s).card = (splice P Q ∩ s).card :=
  src.splice_count_eq subQ s eq

theorem Source.splice_region (src : Source h t j ps) (P : UMP.Selection n)
    (subQ : ∀ i, Q i ⊆ localSupport univ i.val) (z : Node n r N)
    (out : ∀ i : ↥(wallKids s Z t j H), z ∉ i.val) :
    z ∈ region s Z t j (s ∆ P) ↔ z ∈ region s Z t j (s ∆ splice P Q) := by
  rw [region,region,mem_band,mem_band,touch_toggle,touch_toggle]
  apply or_congr_left
  have outside (x) (d) (hz : Sum.inl (x,d) = z) (i : ↥(wallKids s Z t j H)) :
      x ∉ localSupport univ i.val := by
    intro m
    obtain ⟨_,b,mb⟩ := mem_filter.mp m
    exact out i (hz ▸ (src.real_complete (kid_data i).1 x d).mpr
      ((src.real_complete (kid_data i).1 x b).mp mb))
  constructor
  · rintro ⟨x,m,d,hz⟩
    exact ⟨x,mem_union_left _ (directPart_iff.mpr ⟨m,outside x d hz⟩),d,hz⟩
  · rintro ⟨x,m,d,hz⟩
    have md := directPart_iff.mpr ⟨m,outside x d hz⟩
    rw [splice_direct P subQ] at md
    exact ⟨x,(directPart_iff.mp md).1,d,hz⟩

omit [Field F] in
theorem splice_override (P : UMP.Selection n)
    (subQ : ∀ i, Q i ⊆ localSupport univ i.val)
    (R : ↥(wallKids s Z t j H) → UMP.Selection n) :
    splice (splice P Q) R = splice P R := by
  unfold splice
  rw [show directPart (directPart P (wallKids s Z t j H) ∪ univ.biUnion Q)
    (wallKids s Z t j H) = _ from splice_direct P subQ]

omit [Field F] in
theorem splice_recover (P : UMP.Selection n)
    (subQ : ∀ i, Q i ⊆ localSupport univ i.val) :
    splice (splice P Q) (fun i : ↥(wallKids s Z t j H) => localSupport P i.val) = P := by
  rw [splice_override P subQ]
  exact splice_self P _

end UMP.HI.PhaseLink.Reduced
