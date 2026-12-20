import UMP.HIWallCounts
import UMP.HIWallHeight
import UMP.HIWallTestCache

/-! # Truncating a wall before running its local solver

One surplus is contributed by the split tip, on its actual side. A
nonzero probe requires enough real pairs on *both* sides and an allowed
height. These conditions use only the logged wall, without any support,
test, descendant cache or external completion.
-/
namespace UMP.HI.PhaseLink.Reduced.Static
set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell.ChainWidth
open scoped symmDiff

variable {F : Type} [Field F] {n r N j k d : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Wall n r N} {q : Node n r N × Node n r N}

theorem tip_eq (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (mq : q ∈ keptPairs s Z t j) (l : q.1 ∈ H) (out : q.2 ∉ H) :
    lookupTip s Z t j H = q.1 := by
  let E := (keptPairs s Z t j).filter fun q => q.1 ∈ H ∧ q.2 ∉ H
  let B := E.image Prod.fst
  let := LinearOrder.lift' wallID (wallID_inj (n := n) (r := r) (N := N))
  have non : B.Nonempty := ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mq,l,out⟩)⟩
  obtain ⟨p,mp,eq⟩ := mem_image.mp (Finset.min'_mem _ non)
  have same : p = q := c.reduced_external_buds.split_unique cut
    (mem_filter.mp mp) ⟨mq,l,out⟩
  rw [lookupTip,dite_eq_left non,← eq,same]

def sideCap (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (b : Bool) :=
  2 * (localSupport (sideSet s b) H).card +
    (decide ((setup s Z N).base (lookupTip s Z t j H) = b)).toNat

def limit (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) : ℕ :=
  let D := ((setup s Z N).frozen t j).positivePart
  let p := D.level (lookupTip s Z t j H)
  min (capacity H) (min (D.nodeTime H - 2*p).toNat
    (min (sideCap s Z t j H true) (sideCap s Z t j H false)))

theorem side_bound (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (nz : localColumn s Z t j ps H P ≠ 0) (b : Bool) :
    (localSupport P H).card ≤ sideCap s Z t j H b := by
  obtain ⟨q,mq,l,out,_⟩ := c.reduced_external_buds.split _ cut
  rw [sideCap,tip_eq c cut mq l out]
  have e := c.src.below_count cut (Subset.refl H) mq l out nz b
  have z := card_le_card (inter_subset_right (s₁ := P) (s₂ := localSupport (sideSet s b) H))
  omega

variable [DecidableEq F] {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}

theorem limit_of_nonzero (c : Contacts h t j ps) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N d).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (nz : localColumn s Z t j ps H P ≠ 0) :
    (localSupport P H).card ≤ limit s Z t j H := by
  refine le_min (card_le_card ?_) (le_min ?_ (le_min (side_bound c cut nz true)
    (side_bound c cut nz false)))
  · exact fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
  obtain ⟨q,mq,l,out,_⟩ := c.reduced_external_buds.split _ cut
  obtain ⟨u,ne⟩ := Function.ne_iff.mp nz
  obtain ⟨z,mz,_,pass,_⟩ := localColumn_support ne
  have inside : z ∈ H := (mem_inter.mp (mem_filter.mp mz).1).2
  have ht := c.eligible_level cut mq l out (pass _ (local_gate_self c.src cut (s ∆ P)) inside).2
  have hi := (local_height_range h good bound hit cut mq l out inside).2.2.2
  rw [tip_eq c cut mq l out]
  dsimp only at ht
  omega


/-- A failed length check rules out *all* tests at once. The blank row
has no decoded records, even when candidate determinants could cancel. -/
theorem valid_blank (c : Contacts h t j ps) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N d).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (out : limit s Z t j H < k) :
    blank.Valid (localSupport univ H) k (Named.LocalTest s Z t j ps H) := by
  refine ⟨by simp [blank],?_,by simp [blank],by simp [blank],?_⟩
  · simp only [blank,List.length_nil]
    exact linearIndependent_empty_type
  intro R sub num β nonzero
  have all : localSupport R H = R := filter_eq_self.mpr (fun _ m => (mem_filter.mp (sub m)).2)
  have nz : localColumn s Z t j ps H R ≠ 0 := by
    intro e
    exact (Named.localTest_iff _ _ _ _ _ _ _ _).mp nonzero (by rw [e,map_zero])
  have le := limit_of_nonzero c good bound hit cut nz
  rw [all,num] at le
  exact (out.not_ge le).elim

def clamped (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (step : Step n r N F) : Step n r N F :=
  fun H prev k => if k ≤ limit s Z t j H then step H prev k else blank

/-- No obligations are imposed on longer lengths. -/
def WithinLimit (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Frozen.Pivot (Node n r N))) (step : Step n r N F) :=
  ∀ J ∈ cuts s Z t j, ∀ prev : Cache n r N F,
    (∀ C, ExternalBuds.Child ((setup s Z N).frozen t j).positivePart J C →
      CorrectAt s Z t j ps C (prev C)) →
    ∀ i, 0 < i → i ≤ limit s Z t j J →
      (step J prev i).Valid (localSupport univ J) i (Named.LocalTest s Z t j ps J)

variable {step : Step n r N F}

theorem WithinLimit.correct (w : WithinLimit s Z t j ps step) (c : Contacts h t j ps)
    (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N d).1 = .hit (t,ds) j x y) :
    CorrectStep s Z t j ps (clamped s Z t j step) := by
  intro J cut prev valid i lo _
  rw [clamped]
  split
  · exact w J cut prev valid i lo (by assumption)
  · exact valid_blank c good bound hit cut (by omega)

/-- The second projection counts actual materialized lengths. No
padding cells are stored, even on nested walls. -/
def compact (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (step : Step n r N F) : List (Wall n r N) → Cache n r N F × ℕ
  | [] => (fun _ _ => blank,0)
  | J :: l =>
    let prev := compact s Z t j step l
    let single := step J prev.1
    let values := (List.range (limit s Z t j J)).map fun i => single (i+1)
    (fun C => if C = J then fun k => values[k-1]?.getD blank else prev.1 C,
      prev.2 + values.length)

omit [DecidableEq F] [Field F] in
theorem limit_le : limit s Z t j H ≤ capacity H := min_le_left _ _

omit [DecidableEq F] in
theorem compact_eq (l : List (Wall n r N)) :
    (compact s Z t j step l).1 = (build (clamped s Z t j step) l).1 := by
  induction l with
  | nil => rfl
  | cons J l ih =>
    funext C
    by_cases same : C = J
    · subst C
      funext k
      have le : limit s Z t j J ≤ capacity J := limit_le
      by_cases lo : k-1 < limit s Z t j J
      · have hi : k-1 < capacity J := lt_of_lt_of_le lo le
        simp [compact,build,clamped,lo,hi,ih]
      · by_cases hi : k-1 < capacity J
        · simp [compact,build,clamped,lo,hi]
        · simp [compact,build,lo,hi]
    · simp [compact,build,same,ih]

omit [DecidableEq F] in
theorem compact_count {l : List (Wall n r N)} (nd : l.Nodup) :
    (compact s Z t j step l).2 = ∑ J ∈ l.toFinset, limit s Z t j J := by
  induction l with
  | nil => simp [compact]
  | cons J l ih =>
    obtain ⟨ne,dist⟩ := List.nodup_cons.mp nd
    simp only [compact,List.length_map,List.length_range,List.toFinset_cons,ih dist,
      sum_insert (show J ∉ l.toFinset by simpa),add_comm]

theorem limit_clock (c : Contacts h t j ps) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N d).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) : limit s Z t j H ≤ 2*t.tick H + 1 := by
  obtain ⟨q,mq,l,out,_⟩ := c.reduced_external_buds.split _ cut
  have lo := (local_height_range h good bound hit cut mq l out l).1
  unfold limit
  dsimp only
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  rw [tip_eq c cut mq l out,logged_nodeTime h good bound hit cut]
  omega

end UMP.HI.PhaseLink.Reduced.Static
