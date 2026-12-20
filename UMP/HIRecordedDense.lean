import UMP.ThreePanelPipeline
import UMP.HIShellStagePass
import UMP.HIStaticPass

/-!
# Simultaneous dense opening and one logged pass per remaining short layer

The dictionary that goes into the length-five layer is exactly the output
of the numerical length-three sweep. Search events include all reported
records and the visits of the opening comparison. No instruction cost
is assigned to any of those events here.
-/

namespace UMP.HI.Face.Stair.Logged
open Dictionary Augment Reverse Layers PhaseLink.Reduced Virtual
set_option synthInstance.maxSize 1024

variable {F : Type} [Field F] [DecidableEq F] {n r b q k : ℕ}
    {A : PairMatrix F r n} {make : Builder F n r}

/-- A builder may use mixed per-stage bases. Its output is compared at
the level of the input device, before any call to the root sweep. -/
def SuppliesStages (A : PairMatrix F r n) (make : Builder F n r) : Prop :=
  ∀ {s : Selection n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z} {a : ℕ}
    {t : State (Name n r) F} {ds : List (Step2 (Name n r))} {x y : Name n r},
    2 ≤ a → a < longLayer r →
    ∀ (h : Completed A s Z) (good : Stored.unpack T = fundamental h), Ready A a s →
      ∀ hit : (scheduleLog T (2*n+r) (a+1)).1 = .hit (t,ds) a x y,
      let c := scheduleLog_contacts h good (Nat.le_add_right (2*n) r) hit
      ∃ (m : ∀ i, Fin (cutoff c i) → List (Selection n)),
        Layout.StagedBases m (groupOf s Z t a) (groupColumn s Z t a (ds.map Step2.pivot)) ∧
        (∀ H b, Nonempty (BudSites m (ds.map Step2.pivot) H b)) ∧
        ∃ order : LinearOrder (ShellGroup s Z t a),
          make s Z a t (ds.map Step2.pivot) = c.stagePass order m

theorem SuppliesStages.provides (w : SuppliesStages A make) (ha : Admissible A) :
    Provides A make := by
  intro s Z T a t ds x y lo hi h good rd hit erased _
  obtain ⟨m,built,buds,order,eq⟩ := w lo hi h good rd hit
  rw [eq]
  exact Contacts.stagePass_certified _ (schedule_levels h good (Nat.le_add_right _ _) erased)
    ha order built (fun i b => Classical.choice (buds i b))

structure Combined (F : Type) (r n : ℕ) where
  one : UnitBatch.Output F r n
  three : Three.Batch.Output F r n
  run : Summary F n r

def Combined.events (z : Combined F r n) :=
  z.three.visits + z.run.records + z.run.tests + z.run.suffixRun.probes + z.run.visits

variable (p : Virtual.Plan r (n*2) b) (R : Rect.Seed F q k) (hq : 2 ≤ q)

def dense (make : Builder F n r) (A : PairMatrix F r n) : Combined F r n :=
  let u := UnitBatch.Dense.finish p R hq A
  let z := Three.Batch.Dense.finish (Stored.unpack u.table)
  ⟨u,z,stages make (longLayer r - 2) 2 z.table⟩

omit [DecidableEq F] in
theorem Account.events (ha : Admissible A) {z : Combined F r n} {len : ℕ → ℕ}
    (paid : Account z.run (longLayer r - 2) len)
    (three : z.three.visits ≤ 2*r + 4*n + 20*n*r) :
    (z.events : ℝ) ≤ 342 * (↑(2*n) : ℝ) * r * Cost.searchBudget r len := by
  let m := 1 + (Cost.short r).card + (Cost.tail r len).card
  have op : longLayer r - 2 ≤ m := by
    have := short_openings r
    unfold m
    omega
  have hr : 1 ≤ r := ha.1
  have hn : r ≤ 2*n := by
    have h := Matrix.rank_le_card_width A
    rw [ha.2] at h
    simpa [Nat.mul_comm] using h
  have h₁ : r ≤ 2*n*r := Nat.le_mul_of_pos_left _ (hr.trans hn)
  have h₂ : 2*n ≤ 2*n*r := Nat.le_mul_of_pos_right _ hr
  have a : z.three.visits ≤ 14 * (2*n*r) := by
    rw [Nat.mul_assoc 20,Nat.mul_assoc 2 n r] at *
    omega
  have a' := a.trans (Nat.le_mul_of_pos_right _ (show 0 < m by unfold m;omega))
  have b' := paid.records.trans (Nat.mul_le_mul op h₂)
  have extra : z.three.visits + z.run.records ≤ 15*(2*n)*r*m :=
    (Nat.add_le_add a' b').trans_eq (by ring)
  have tail := paid.search
  have ee : ((z.three.visits + z.run.records : ℕ) : ℝ) ≤
      15 * (↑(2*n) : ℝ) * r * Cost.searchBudget r len := by
    unfold m at extra
    unfold Cost.searchBudget
    exact_mod_cast extra
  unfold Combined.events
  rw [Nat.add_assoc (z.three.visits + _), Nat.add_assoc (z.three.visits + _), Nat.cast_add]
  exact (add_le_add ee tail).trans_eq (by ring)

theorem dense_spec [Fintype F] (ad : Admissible A) (build : Provides A make) (hb : 0 < b) :
    let z := dense p R hq make A
    let out := z.run.suffixRun
    Optimal A out.last ∧ out.toSnapshot.valid A ∧
      (∃ l, Route A ∅ l out.last ∧ Account z.run (longLayer r - 2) (lengths ∅ l) ∧
        (z.events : ℝ) ≤ 342 * (↑(2*n) : ℝ) * r * Cost.searchBudget r (lengths ∅ l)) ∧
      z.three.chosen.card = z.one.chosen.card + z.three.hits ∧
      distance z.one.chosen z.three.chosen = 3*z.three.hits ∧
      z.three.visits ≤ 2*r + 4*n + 20*n*r := by
  let z := dense p R hq make A
  have agree : z.three = Three.Batch.openBoth p R hq A := by
    unfold z dense
    rw [UnitBatch.Dense.finish_eq]
    simp only [Three.Batch.Dense.finish_eq]
    rfl
  have base : z.one.chosen = (UnitPhase.first A).2 := by
    unfold z dense
    rw [UnitBatch.Dense.finish_eq]
    exact (UnitBatch.finish_spec p R hq A hb).1.eq_first
  have h := Three.Batch.openBoth_spec p R hq A hb
  dsimp only at h
  rw [← agree,← base] at h
  obtain ⟨⟨pre,seg,last⟩,rd,⟨hh,good⟩,cnt,dist,cost⟩ := h
  obtain ⟨val,l,run,paid⟩ := stages_spec (f := longLayer r-2) build hh good rd le_rfl
    (by unfold longLayer; omega)
  have acct : Account z.run (longLayer r-2) (lengths ∅ (pre ++ l)) :=
    paid.prefixing (fun _ => Route.lengths_prefix last)
  exact ⟨run.optimal,val,⟨pre ++ l,seg.join run,acct,acct.events ad cost⟩,cnt,dist,cost⟩

theorem dense_uniform (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k) (C : ℝ), 0 < C ∧
    ∀ r n : ℕ, ∀ A : PairMatrix F r n, ∀ ha : Admissible A, ∀ make : Builder F n r,
      SuppliesStages A make ∨ SuppliesWalls A make →
      let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
      let z := dense p R hq make A
      let out := z.run.suffixRun
      Optimal A out.last ∧ out.toSnapshot.valid A ∧
      (∃ l, Route A ∅ l out.last ∧ Account z.run (longLayer r - 2) (lengths ∅ l) ∧
        (z.events : ℝ) ≤ 342 * (↑(2*n) : ℝ) * r * Cost.searchBudget r (lengths ∅ l)) ∧
      (z.one.work:ℝ) ≤ C * (↑(n*2):ℝ) * r * Real.sqrt r * (r:ℝ)^δ ∧
      z.one.flushes = 2*z.one.chosen.card / rootUp r + 1 ∧
      z.three.chosen.card = z.one.chosen.card + z.three.hits ∧
      distance z.one.chosen z.three.chosen = 3*z.three.hits ∧
      z.three.visits ≤ 2*r + 4*n + 20*n*r := by
  obtain ⟨q,k,hq,R,C,hc,cost⟩ := UnitBatch.Dense.uniform F hδ
  refine ⟨q,k,hq,R,C,hc,?_⟩
  intro r n A ha make supply p z out
  have build : Provides A make := by
    rcases supply with e|e
    · exact e.provides ha
    · exact Constructs.provides ha e.constructs
  obtain ⟨_,_,f,w⟩ := cost r n A ha
  obtain ⟨opt,val,route,rest⟩ := dense_spec p R hq ha build (Nat.succ_pos _)
  exact ⟨opt,val,route,w,f,rest⟩

end UMP.HI.Face.Stair.Logged
