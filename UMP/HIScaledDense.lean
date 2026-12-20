import UMP.HIScaledPass
import UMP.HIRecordedDense

/-! # Representative-based builders for the combined logged algorithm

The representative check is local to actual listed records on actual hits.
No comparison with a sweep using exact cofactor entries is required.
-/
namespace UMP.HI.Face.Stair.Logged
open Dictionary Augment Reverse Layers PhaseLink.Reduced Virtual
set_option synthInstance.maxSize 1024

variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ}
    {A : PairMatrix F r n} {make : Builder F n r}

def SuppliesScaledStages (A : PairMatrix F r n) (make : Builder F n r) : Prop :=
  ∀ {s : Selection n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z} {a : ℕ}
    {t : State (Name n r) F} {ds : List (Step2 (Name n r))} {x y : Name n r},
    2 ≤ a → a < longLayer r →
    ∀ (h : Completed A s Z) (good : Stored.unpack T = fundamental h), Ready A a s →
      ∀ hit : (scheduleLog T (2*n+r) (a+1)).1 = .hit (t,ds) a x y,
      let c := scheduleLog_contacts h good (Nat.le_add_right (2*n) r) hit
      ∃ (m : ∀ i, Fin (cutoff c i) → List (Selection n)),
        Layout.StagedBases m (groupOf s Z t a) (groupColumn s Z t a (ds.map Step2.pivot)) ∧
        (∀ H b, Nonempty (BudSites m (ds.map Step2.pivot) H b)) ∧
        ∃ (order : LinearOrder (ShellGroup s Z t a)), ∃ y,
          Layout.MatchesMenu (Layout.staged m) (groupColumn s Z t a (ds.map Step2.pivot)) y ∧
          make s Z a t (ds.map Step2.pivot) = c.scaledStagePass order m y

theorem SuppliesScaledStages.provides (w : SuppliesScaledStages A make) (ha : Admissible A) :
    Provides A make := by
  intro s Z T a t ds x y lo hi h good rd hit erased _
  obtain ⟨m,built,buds,order,rep,rel,eq⟩ := w lo hi h good rd hit
  rw [eq]
  exact Contacts.scaledStagePass_certified _ (schedule_levels h good (Nat.le_add_right _ _) erased)
    ha order built (fun i b => Classical.choice (buds i b)) rel

theorem SuppliesStages.scaled (w : SuppliesStages A make) :
    SuppliesScaledStages A make := by
  intro s Z T a t ds x y lo hi h good rd hit
  obtain ⟨m,built,buds,order,eq⟩ := w lo hi h good rd hit
  exact ⟨m,built,buds,order,_,Layout.MatchesMenu.refl _ _,eq⟩

theorem dense_uniform_provides (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k) (C : ℝ), 0 < C ∧
    ∀ r n : ℕ, ∀ A : PairMatrix F r n, ∀ ha : Admissible A, ∀ make : Builder F n r,
      Provides A make →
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
  intro r n A ha make build p z out
  obtain ⟨_,_,f,w⟩ := cost r n A ha
  obtain ⟨opt,val,route,rest⟩ := dense_spec p R hq ha build (Nat.succ_pos _)
  exact ⟨opt,val,route,w,f,rest⟩

theorem dense_uniform_scaled (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k) (C : ℝ), 0 < C ∧
    ∀ r n : ℕ, ∀ A : PairMatrix F r n, ∀ ha : Admissible A, ∀ make : Builder F n r,
      SuppliesScaledStages A make →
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
  obtain ⟨q,k,hq,R,C,hc,run⟩ := dense_uniform_provides F hδ
  exact ⟨q,k,hq,R,C,hc,fun r n A ha make w => run r n A ha make (w.provides ha)⟩

end UMP.HI.Face.Stair.Logged
