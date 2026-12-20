import UMP.RootProfile
import UMP.RootOrderStream

/-!
# From a successful same-level stack to a persistent active prefix

The numerical table is over F and the projective directions over K. The
scan filters out dead options, whose coefficients may be arbitrary.
Colors are required only to be sound. A final failed child can coarsen
the classes even if the next candidate is immediately successful.
-/

namespace UMP.Root.UnitStep
open UMP.Profile

variable {K F R S G : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq G]
variable {xs : List R} {r n : R → S → K} {color : R → G} {e f : R} {c d : R → F}

/-- Successful endpoints really occur in the filtered order. -/
theorem scan_mem (out : scan xs c d color = some (e,f)) : e ∈ xs ∧ f ∈ xs := by
  unfold scan at out
  split at out
  · contradiction
  rename_i a ha
  have ma := List.mem_of_find?_eq_some ha
  split at out
  · contradiction
  rename_i b hb
  have mb := List.mem_of_find?_eq_some hb
  split at out
  · cases out; exact ⟨ma,mb⟩
  split at out
  · contradiction
  rename_i g hg
  have mg := List.mem_of_find?_eq_some hg
  split at out
  · cases out; exact ⟨ma,mg⟩
  · cases out; exact ⟨mb,mg⟩

/-- Only the endpoints of an actual merge have to be live. -/
theorem joinSound (sound : Sound r color) (he : r e ≠ 0) (hf : r f ≠ 0)
    (fail : Parallel (r e) (r f)) : Sound r (merge color e f) := by
  intro i j hij
  unfold merge at hij
  split at hij <;> split at hij
  · rename_i hi hj
    exact sound i j (hi.trans hj.symm)
  · rename_i hi _
    exact ((sound i f hi).trans_live fail.symm hf).trans_live (sound e j hij) he
  · rename_i _ hj
    exact ((sound i e hij).trans_live fail he).trans_live (sound f j hj.symm) hf
  · exact sound i j hij

omit [DecidableEq F] [DecidableEq G] in
theorem Progress.sound (h : Progress r n e f) (sound : Sound r color) : Sound n color := by
  intro i j same
  by_contra ne
  have old := h.ties i j ((independent_iff _ _).mpr ne)
  exact (independent_iff _ _).mp old (sound i j same)

variable {test : R → R → Bool} {fuel : ℕ}

/-- For a positive result, soundness of rejections alone suffices to
transfer the ordered-pivot certificate. -/
theorem filtered_order [DecidableEq R] (live : ∀ i ∈ xs, r i ≠ 0) (sound : Sound r color)
    (no : ∀ i ∈ xs, ∀ j ∈ xs, test i j ≠ true → Parallel (r i) (r j))
    (out : (Cursor.run xs c d test fuel color).out = some (e,f)) :
    ∃ final : R → G, Sound r final ∧
      (∀ i j, color i = color j → final i = final j) ∧ OrderedPivot xs c d final e f := by
  rw [Cursor.run_eq] at out
  induction fuel generalizing color with
  | zero => simp [retry] at out
  | succ fuel ih =>
    rw [retry] at out
    split at out
    · contradiction
    · rename_i i j hit
      split at out
      · cases out
        exact ⟨color,sound,fun _ _ h => h,scan_order hit⟩
      · rename_i miss
        obtain ⟨mi,mj⟩ := scan_mem hit
        have joined := joinSound sound (live i mi) (live j mj) (no i mi j mj miss)
        obtain ⟨final,valid,coarse,pivot⟩ := ih joined out
        exact ⟨final,valid,fun a b eq => coarse a b (Cursor.coarser_merge color i j a b eq),pivot⟩

/-- The two survivor-color premises of the prefix lemma follow from the
success stack itself. Subsequent extra retirements are harmless. -/
theorem Progress.good [DecidableEq R] (step : Progress r n e f)
    (sound : Sound r color) {active keep : R → Bool}
    (screen : ∀ i, active i = true ↔ r i ≠ 0)
    (survive : ∀ i, keep i = true → n i ≠ 0)
    (no : ∀ i, r i ≠ 0 → ∀ j, r j ≠ 0 → test i j ≠ true → Parallel (r i) (r j))
    (out : (Cursor.run (xs.filter active) c d test fuel color).out = some (e,f)) :
    Cursor.Good G xs (.pivot c d e f keep) := by
  have live (i : R) (hi : i ∈ xs.filter active) : r i ≠ 0 :=
    (screen i).mp (List.mem_filter.mp hi).2
  obtain ⟨final,valid,_,pivot⟩ := filtered_order live sound
    (fun i mi j mj => no i (live _ mi) j (live _ mj)) out
  refine ⟨active,final,pivot,?_⟩
  intro i hi
  have hn := survive i hi
  exact ⟨(screen _).mpr (step.live i hn),
    fun eq => (independent_iff _ _).mp (step.left i hn) (valid _ _ eq),
    fun eq => (independent_iff _ _).mp (step.right i hn) (valid _ _ eq)⟩

omit [DecidableEq F] [DecidableEq G] in
/-- A masked table suffices on the active rows for the true Schur formula.
The two consumed inputs are forced live by the lower stack. -/
theorem Progress.mask_update {p : Pivot R F} (step : Progress r n p.e p.f)
    {active keep : R → Bool} (screen : ∀ i, active i = true ↔ r i ≠ 0)
    (survive : ∀ i, keep i = true → n i ≠ 0) (z : R → F) :
    Cursor.masked keep (eliminate2 p.v p.w p.e p.f (Cursor.masked active z)) =
      Cursor.masked keep (p.update z) := by
  have he := (screen _).mpr (liveLeft step.picked)
  have hf := (screen _).mpr (liveLeft (swap step.picked))
  funext i
  by_cases hk : keep i = true
  · have hi := (screen _).mpr (step.live i (survive i hk))
    simp only [Cursor.masked, hk, hi, he, hf, eliminate2, ↓reduceIte]
    rfl
  · simp [Cursor.masked,hk]

variable [Fintype R] {σ : F →+* K}

omit [DecidableEq G] in
/-- Use the streaming probe to compute the next exact liveness flag.
The result tests a polynomial identity without assigning any weights. -/
theorem probe_zero (σ : F →+* K) (covers : ∀ i, i ∈ xs)
    {active : R → Bool} (screen : ∀ i, active i = true ↔ r i ≠ 0)
    {rest : List R} (h : Cursor.Gap xs rest (Cursor.masked active c)) :
    (Cursor.seek (Cursor.nz (Cursor.masked active c)) rest).rest.head? = none ↔
      pass r (σ ∘ c) = 0 := by
  rw [h.hit, List.find?_eq_none,pass_zero]
  constructor
  · intro no i hi
    have zero := no i (covers i)
    have hh := (screen _).mpr hi
    have eq : c i = 0 := by simpa [Cursor.nz,Cursor.masked,hh] using zero
    simp [eq]
  · intro zero i _
    by_cases hi : active i = true
    · have hci := zero i ((screen i).mp hi)
      have eq : c i = 0 := σ.injective (hci.trans (map_zero σ).symm)
      simp [Cursor.nz,Cursor.masked,eq]
    · simp [Cursor.nz,Cursor.masked,hi]


omit [Fintype R] in
theorem scan_miss (miss : scan xs c d color = none)
    (i : R) (hi : i ∈ xs) (j : R) (hj : j ∈ xs) (cross : Cross c d i j) :
    color i = color j := by
  unfold scan at miss
  split at miss
  · rename_i ha
    exact False.elim (List.find?_eq_none.mp ha i hi (decide_eq_true cross.left))
  rename_i a ha
  have hit : Incident c d a := by simpa only [decide_eq_true_eq] using List.find?_some ha
  split at miss
  · rename_i hb
    have same (t : R) (ht : t ∈ xs) (h : Incident c d t) : color t = color a := by
      by_contra ne
      exact List.find?_eq_none.mp hb t ht (decide_eq_true (And.intro h ne))
    exact (same i hi cross.left).trans (same j hj cross.flip.left).symm
  split at miss
  · contradiction
  split at miss
  · rename_i hg
    have row (t : R) (ht : t ∈ xs) : ¬ Cross c d a t :=
      fun yes => List.find?_eq_none.mp hg t ht (decide_eq_true yes)
    exact False.elim (tied_rows hit (fun h => row i hi h.flip) (row j hj) cross)
  split at miss <;> contradiction

/-- The failed-child specification can be propagated from the preceding
level. Only a comparison on active rows is ever requested. -/
theorem filtered_success [DecidableEq R] (σ : F →+* K) (xs : List R)
    (order : ∀ i, i ∈ xs ↔ r i ≠ 0) (sound : Sound r color)
    (ok : ∀ i, r i ≠ 0 → ∀ j, r j ≠ 0 → (test i j = true ↔ Independent (r i) (r j)))
    (c d : R → F) (enough : numClasses color < fuel) :
    (Cursor.run xs c d test fuel color).out.isSome = true ↔
      Independent (pass r (σ ∘ c)) (pass r (σ ∘ d)) := by
  rw [Cursor.run_eq, pass_pair]
  simp only [Cross,Function.comp_apply,← map_mul,ne_eq,σ.injective.eq_iff]
  induction fuel generalizing color with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ fuel ih =>
    rw [retry]
    cases out : scan xs c d color with
    | none =>
      constructor
      · intro h; contradiction
      · rintro ⟨i,j,cross,yes⟩
        have hi := (order i).mpr (liveLeft yes)
        have hj := (order j).mpr (liveLeft (swap yes))
        exact False.elim ((independent_iff _ _).mp yes (sound _ _ (scan_miss out i hi j hj cross)))
    | some pair =>
      obtain ⟨i,j⟩ := pair
      obtain ⟨mi,mj⟩ := scan_mem out
      have li := (order i).mp mi
      have lj := (order j).mp mj
      have ord := scan_order out
      by_cases pos : test i j = true
      · simp only [pos,↓reduceIte]
        exact ⟨fun _ => ⟨i,j,ord.cross,(ok i li j lj).mp pos⟩,fun _ => rfl⟩
      · have neg : Parallel (r i) (r j) :=
          of_not_not fun hn => pos ((ok i li j lj).mpr ((independent_iff _ _).mpr hn))
        simp only [pos]
        exact ih (joinSound sound li lj neg)
          (lt_of_lt_of_le (merge_decreases color i j ord.diff) (Nat.le_of_lt_succ enough))


/-- Executable reference interface for a fixed snapshot. The definition
is compositional and makes no claim about sharing recursive calls. -/
structure Readout (R : Type*) where
  active : R → Bool
  test : R → R → Bool

def Readout.exactOn (q : Readout R) (r : R → S → K) : Prop :=
  (∀ i, q.active i = true ↔ r i ≠ 0) ∧
    ∀ i j, q.test i j = true ↔ Independent (r i) (r j)

def initial [DecidableEq S] (a : S → Bool) : Readout S :=
  ⟨a,fun i j => decide (a i = true ∧ a j = true ∧ i ≠ j)⟩

omit [DecidableEq F] [DecidableEq G] in
theorem initial_exact (F : Type*) [Field F] [DecidableEq S] (a : S → Bool) :
    (initial a).exactOn (source F a) := by
  refine ⟨fun i => (source_live F a i).symm,?_⟩
  intro i j
  simp only [initial,decide_eq_true_eq]
  constructor
  · rintro ⟨hi,hj,ne⟩
    exact source_pair _ hi hj ne
  · intro yes
    refine ⟨(source_live F a i).mp (liveLeft yes),
      (source_live F a j).mp (liveLeft (swap yes)),?_⟩
    rintro rfl
    exact (independent_iff _ _).mp yes (fun _ _ => mul_comm _ _)

variable {J : Type*}

def Readout.next (q : Readout R) (xs : List R) (color : R → G) (A : J → R → F) :
    Readout J where
  active j := (xs.find? (Cursor.nz (Cursor.masked q.active (A j)))).isSome
  test i j := (Cursor.run (xs.filter q.active) (A i) (A j) q.test
    (numClasses color + 1) color).out.isSome

theorem Readout.exactOn.next [DecidableEq R] {q : Readout R} (good : q.exactOn r)
    (σ : F →+* K) (covers : ∀ i, i ∈ xs) (sound : Sound r color) (A : J → R → F) :
    (q.next xs color A).exactOn (fun j => pass r (σ ∘ A j)) := by
  constructor
  · intro j
    have gap : Cursor.Gap xs xs (Cursor.masked q.active (A j)) := ⟨[],rfl,by simp⟩
    have h := probe_zero σ covers good.1 gap
    rw [gap.hit] at h
    simp only [Readout.next, Option.isSome_iff_ne_none, ne_eq, h]
  · intro i j
    exact filtered_success σ (xs.filter q.active) (by simp [covers,good.1]) sound
      (fun i _ j _ => good.2 i j) _ _ (Nat.lt_succ_self _)


/-- Bridge the successful stack, the actual resumed comparison and the
streaming liveness probe. The same unread suffix is valid after the
unmasked base-field Schur step followed by the new activity filter. -/
theorem Round.cursor {F K S R G : Type} [Field F] [DecidableEq F] [Field K]
    [DecidableEq R] [DecidableEq S] [DecidableEq G] {σ : F →+* K}
    {r n : R → S → K} {p : Pivot R F} (run : Round F S σ r n p.e p.f)
    {q q' : Readout R} (old : q.exactOn r) (new : q'.exactOn n)
    {color : R → G} (sound : Sound r color)
    {xs rest : List R} {fuel : ℕ} {z : R → F}
    (out : (Cursor.run (xs.filter q.active) p.v p.w q.test fuel color).out = some (p.e,p.f))
    (gap : Cursor.Gap xs rest (Cursor.masked q.active z)) :
    Cursor.Gap xs rest (Cursor.masked q'.active (p.update z)) := by
  have survive := fun i => (new.1 i).mp
  have no (i : R) (_ : r i ≠ 0) (j : R) (_ : r j ≠ 0) (h : q.test i j ≠ true) :
      Parallel (r i) (r j) :=
    of_not_not fun ne => h ((old.2 i j).mpr ((independent_iff _ _).mpr ne))
  have ok := run.valid.good sound old.1 survive no out
  rw [← Progress.mask_update (p := p) run.valid old.1 survive]
  exact gap.pivot ok


/-- Compose one successful level from its lower one. The successful scan
supplies the minor. Both new comparators and all old probe cursors are
justified for the resulting unmasked Schur table. -/
theorem Round.extend {F K S R G J : Type} [Field F] [DecidableEq F] [Field K]
    [Fintype R] [DecidableEq R] [DecidableEq S] [DecidableEq G] {σ : F →+* K}
    {r n : R → S → K} {e f : R} (run : Round F S σ r n e f)
    {q q' : Readout R} (old : q.exactOn r) (new : q'.exactOn n)
    {color : R → G} (sound : Sound r color)
    {xs : List R} (covers : ∀ i, i ∈ xs) (A : J → R → F) (v w : J)
    (out : (Cursor.run (xs.filter q.active) (A v) (A w) q.test
      (numClasses color + 1) color).out = some (e,f)) :
    let B := fun j => eliminate2 (A v) (A w) e f (A j)
    let before := fun j => pass r (σ ∘ A j)
    let after := fun j => pass n (σ ∘ B j)
    Round F S ((asGeneric R K).comp (MvPolynomial.C.comp σ)) before after v w ∧
    (q.next xs color A).exactOn before ∧
    (q'.next xs color B).exactOn after ∧
    ∀ j rest, Cursor.Gap xs rest (Cursor.masked q.active (A j)) →
      Cursor.Gap xs rest (Cursor.masked q'.active (B j)) := by
  have live (i : R) (hi : i ∈ xs.filter q.active) : r i ≠ 0 :=
    (old.1 i).mp (List.mem_filter.mp hi).2
  have no (i : R) (_ : i ∈ xs.filter q.active) (j : R) (_ : j ∈ xs.filter q.active)
      (h : q.test i j ≠ true) : Parallel (r i) (r j) :=
    of_not_not fun ne => h ((old.2 i j).mpr ((independent_iff _ _).mpr ne))
  obtain ⟨_,_,_,ordered⟩ := filtered_order live sound no out
  let p : Pivot R F := ⟨e,f,A v,A w,ordered.cross⟩
  exact ⟨.rise A v w p rfl rfl run, old.next σ covers sound A,
    new.next σ covers (run.valid.sound sound) (fun j => p.update (A j)),
    fun j _ gap => cursor (p := p) run old new sound out gap⟩


/-- Fixed row IDs over successive successful augmentations. -/
inductive History (R S K : Type*) [Field K] : ℕ → (R → S → K) → Prop where
  | empty (r : R → S → K) : History R S K 0 r
  | step {r n : R → S → K} {e f : R} {t : ℕ} (ok : Progress r n e f)
      (rest : History R S K t n) : History R S K (t+1) r

omit [DecidableEq F] [DecidableEq G] in
/-- Every level of a successful stack loses two distinct old live IDs.
This bounds pivot counts in both dimensions of the numerical panel when
a history is available at each of its two consecutive levels. -/
theorem History.capacity {t : ℕ} (hist : History R S K t r) :
    2*t ≤ Fintype.card R := by
  classical
  let alive (u : R → S → K) := Finset.univ.filter (fun i => u i ≠ 0)
  suffices 2*t ≤ (alive r).card from this.trans (Finset.card_le_univ _)
  induction hist with
  | empty => simp
  | @step r n e f t ok _ ih =>
    have same (i : R) : ¬ Independent (r i) (r i) :=
      fun hi => (independent_iff _ _).mp hi (fun _ _ => mul_comm _ _)
    have ne : e ≠ f := by
      rintro rfl
      exact same _ ok.picked
    have de : e ∉ alive n :=
      fun h => same _ (ok.left _ (Finset.mem_filter.mp h).2)
    have df : f ∉ alive n :=
      fun h => same _ (ok.right _ (Finset.mem_filter.mp h).2)
    have sub : insert e (insert f (alive n)) ⊆ alive r := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact liveLeft ok.picked
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact liveLeft (swap ok.picked)
      · exact ok.live i (Finset.mem_filter.mp hi).2
    have bound := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (by simp [ne,de]),
      Finset.card_insert_of_notMem df] at bound
    omega

end UMP.Root.UnitStep
