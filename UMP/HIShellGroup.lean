import UMP.HIReducedFrameBorder
import UMP.HIReducedTip
import UMP.HIShellPrefix

/-!
# Partition into the maximal positive cuts and the remaining real pairs

Even an arbitrary selection of real pairs, together with all active
singletons and the retained auxiliary pairs, gives a slice. No square
minor or completion of this selection is needed.
-/
namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open scoped symmDiff
variable {F : Type} [Field F] {n r N j : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z} {H : Finset (Node n r N)}

def pool (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (v : UMP.Selection n) : Support (Node n r N) where
  vertices := region s Z t j v ∪ Z.image (unitRow n N)
  singles := Z.image (unitRow n N)
  real := (touched s v).image realPair
  dummy := keptPairs s Z t j

theorem Source.dummy_cover (src : Source h t j ps) (x : Node n r N) :
    degree (keptPairs s Z t j) x = Frozen.hit (region s Z t j s) x := by
  let d := Fintype.equivOfCardEq ((dimensions (t := s) h (Subset.refl Z)).mpr h.2)
  have sh : Shape s s j 0 := ⟨rfl,by simp [distance]⟩
  have f := src.materialize sh (Subset.refl Z) (by simp) d
  have m := f.labels.cover x
  rw [f.stored,f.real,f.singles,← f.cover,f.vertex] at m
  simpa [touched,Frozen.hit,degree] using m

theorem Source.dummy_disjoint (src : Source h t j ps) (o : Origin n r) :
    ¬ OnDummy {t with dummy := keptPairs s Z t j} (embed n r (N+1) o) := by
  rintro ⟨e,m,a⟩
  exact src.log.not_original o ⟨e,(mem_filter.mp m).1,a⟩

theorem Source.pool_cover (src : Source h t j ps) (v : UMP.Selection n) :
    (pool s Z t j v).Covers := by
  intro x
  simp only [pool,src.dummy_cover]
  rw [degree,sum_image realPair_inj.injOn]
  rcases x with ⟨i,b⟩|z|q
  · have free := src.dummy_disjoint (.inl (i,b))
    cases b <;> simp [embed] at free <;>
      simp [Frozen.hit,unitRow,region,mem_band,touched,realPair,free]
  · have free := src.dummy_disjoint (.inr z)
    simp [embed] at free
    simp [Frozen.hit,unitRow,region,mem_band,touched,realPair,free]
  · simp [Frozen.hit,unitRow,region,mem_band,touched,realPair]
    exact if_congr (by simp [mem_band,unitRow]) rfl rfl

theorem Source.pool_slice (src : Source h t j ps) (v : UMP.Selection n) :
    ((setup s Z N).view t).Slice j (setup s Z N).roots.toFinset
      (originals (embed n r (N+1))) t.dummy (pool s Z t j v) := by
  refine ⟨src.pool_cover v,?_,?_,filter_subset _ _,Subset.rfl⟩
  · intro z hz
    obtain ⟨i,m,rfl⟩ := mem_image.mp hz
    exact List.mem_toFinset.mpr (setup_layout.roots i m)
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem Source.pool_labels (src : Source h t j ps) (v : UMP.Selection n) :
    ((setup s Z N).frozen t j).Labels ((setup s Z N).view t).time (pool s Z t j v) :=
  (src.slice _ (src.pool_slice v)).1

theorem Source.pool_adm (src : Source h t j ps) (v : UMP.Selection n) :
    ((setup s Z N).frozen t j).positivePart.Admissible (pool s Z t j v) :=
  (src.slice _ (src.pool_slice v)).2

theorem Source.real_complete (src : Source h t j ps) (m : H ∈ cuts s Z t j)
    (e : Fin n) (b : Bool) : Sum.inl (e,b) ∈ H ↔ Sum.inl (e,false) ∈ H := by
  cases b
  · rfl
  · have mem : e ∈ touched s sᶜ := by simp [touched]
    exact ((src.pool_labels sᶜ).complete H (mem_filter.mp m).1 _
      (mem_image_of_mem realPair mem)).symm

theorem Source.singleton_outside (src : Source h t j ps) (m : H ∈ cuts s Z t j)
    (z : Fin r) (hz : z ∈ Z) : unitRow n N z ∉ H :=
  (src.pool_labels s).outside H (mem_filter.mp m).1 _ (mem_image_of_mem _ hz)

abbrev Stray (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) := {e : Fin n // ∀ i : ↥(maxima s Z t j), Sum.inl (e,false) ∉ i.val}

abbrev ShellGroup (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) := ↥(maxima s Z t j) ⊕ Stray s Z t j

noncomputable def groupOf (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (e : Fin n) : ShellGroup s Z t j :=
  if h : ∃ i : ↥(maxima s Z t j), Sum.inl (e,false) ∈ i.val then
    .inl h.choose
  else .inr ⟨e,not_exists.mp h⟩

theorem Source.group_iff (src : Source h t j ps) (e : Fin n) (i : ↥(maxima s Z t j)) :
    groupOf s Z t j e = .inl i ↔ Sum.inl (e,false) ∈ i.val := by
  unfold groupOf
  split
  · rename_i ex
    rw [Sum.inl.injEq]
    exact ⟨fun eq => eq ▸ ex.choose_spec,fun m =>
      by_contra fun ne => disjoint_left.mp (src.disjoint s _ _ ne) ex.choose_spec m⟩
  · rename_i no
    exact ⟨(fun eq => nomatch eq),fun m => (no ⟨i,m⟩).elim⟩

omit [Field F] in
theorem group_direct (e : Fin n) (i : Stray s Z t j) :
    groupOf s Z t j e = .inr i ↔ e = i.val := by
  unfold groupOf
  split
  · rename_i ex
    obtain ⟨q,m⟩ := ex
    exact ⟨(fun eq => nomatch eq),fun eq => (i.property q (eq ▸ m)).elim⟩
  · rw [Sum.inr.injEq,Subtype.ext_iff]

theorem Source.group_part (src : Source h t j ps) (Q : UMP.Selection n)
    (i : ↥(maxima s Z t j)) :
    Face.Stair.part (groupOf s Z t j) Q (.inl i) =
      Q.filter fun e => ∃ d : Bool, Sum.inl (e,d) ∈ i.val := by
  ext e
  simp only [Face.Stair.part,Face.Stair.block,mem_inter,mem_filter,mem_univ,true_and,
    src.group_iff]
  exact and_congr_right fun _ => ⟨fun m => ⟨false,m⟩,by
    rintro ⟨b,m⟩
    exact (src.real_complete (mem_filter.mp i.property).1 e b).mp m⟩

omit [Field F] in
theorem group_singleton (i : Stray s Z t j) :
    Face.Stair.block (groupOf s Z t j) (.inr i) = {i.val} := by
  ext e
  simp [Face.Stair.block,group_direct]

def tipBit (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) : ShellGroup s Z t j → ℕ
  | .inl i => (outerGate s Z t j s i).b.toNat
  | .inr e => 1 - (decide (e.val ∈ s)).toNat

omit [Field F] in
theorem tipBit_le (i : ShellGroup s Z t j) : tipBit s Z t j i ≤ 1 := by
  rcases i with i|e
  · simp only [tipBit]
    cases (outerGate s Z t j s i).b <;> decide
  · exact Nat.sub_le _ _

noncomputable def bud (c : Contacts h t j ps) : ShellGroup s Z t j → Node n r N
  | .inl i => (c.reduced_external_buds.unique_boundary (mem_filter.mp i.property).1).choose
  | .inr e => .inl (e.val,false)

theorem bud_spec (c : Contacts h t j ps) (i : ↥(maxima s Z t j)) :
    ExternalBuds.Boundary (keptPairs s Z t j) i.val (bud c (.inl i)) :=
  (c.reduced_external_buds.unique_boundary (mem_filter.mp i.property).1).choose_spec.left

theorem bud_external (c : Contacts h t j ps) (i : ↥(maxima s Z t j)) :
    ExternalBuds.External ((setup s Z N).frozen t j).positivePart
      (keptPairs s Z t j) (bud c (.inl i)) :=
  c.reduced_external_buds.external (mem_filter.mp i.property).1 (mem_filter.mp i.property).2
    (bud_spec c i)

end UMP.HI.PhaseLink.Reduced
