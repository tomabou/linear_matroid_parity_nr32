import UMP.HIWallTotal
import UMP.Growth

/-!
# Dense opening, one cached wall computation and tiled sweep, carried suffix

Both rectangular seeds depend only on the field and the slack parameter.
The remaining local rule obligation is about a single wall. The counters
cover load slots, sweep and restoration reads and product work.
-/
namespace UMP.HI.Face.Stair.Logged
set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real
variable {F : Type} [Field F] [DecidableEq F] {n r a f u v : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n} {T : Stored.Packed F s Z}
    {δ B : ℝ}

open Virtual
variable {b q k : ℕ} (p : Virtual.Plan r (n*2) b) (R : Rect.Seed F q k) (hq : 2 ≤ q)
    (seed : Rect.Seed F u v) (hu : 2 ≤ u) {rule : Rule F n r}

def priced (rule : Rule F n r) (A : PairMatrix F r n) : Combined F r n × List Charge :=
  let first := UnitBatch.Dense.finish p R hq A
  let three := Three.Batch.Dense.finish (Stored.unpack first.table)
  let z := monitored seed hu rule (longLayer r - 2) 2 three.table
  (⟨first,three,z.1⟩,z.2)

theorem priced_fst (rule : Rule F n r) (A : PairMatrix F r n) :
    (priced p R hq seed hu rule A).1 = dense p R hq (assemble seed hu rule) A := by
  simp only [priced,dense,monitored_fst]

structure Measured (A : PairMatrix F r n) (B δ : ℝ)
    (z : Combined F r n × List Charge) : Prop where
  optimal : Optimal A z.1.run.suffixRun.last
  valid : z.1.run.suffixRun.toSnapshot.valid A
  one_route : ∃ l, Route A ∅ l z.1.run.suffixRun.last ∧
    Account z.1.run (longLayer r - 2) (lengths ∅ l) ∧
    (z.1.events : ℝ) ≤ 342 * (↑(2*n) : ℝ) * r * Cost.searchBudget r (lengths ∅ l) ∧
    Aligned n r B δ z.2 (lengths ∅ l) l.length 2 (longLayer r - 2)
  sweep : ((z.2.map Charge.amount).sum : ℝ) ≤
    (3626+540*B*(4*(r:ℝ))^δ)*(2*n)*r*(3*√(r:ℝ)*Cost.logFactor r)
  repair : ((z.2.map Charge.repair).sum : ℝ) ≤
    allowance n r B δ * (5*√(r:ℝ)*Cost.logFactor r)
  three : z.1.three.chosen.card = z.1.one.chosen.card + z.1.three.hits ∧
    distance z.1.one.chosen z.1.three.chosen = 3*z.1.three.hits ∧
    z.1.three.visits ≤ 2*r + 4*n + 20*n*r

theorem priced_spec [Fintype F] (rate : Rate seed hu B δ) (pos : 0 < B)
    (ad : Admissible A) (w : OnWalls A rule) (hb : 0 < b) :
    Measured A B δ (priced p R hq seed hu rule A) := by
  let z := priced p R hq seed hu rule A
  have agree : z.1.three = Three.Batch.openBoth p R hq A := by
    unfold z priced
    rw [UnitBatch.Dense.finish_eq]
    simp only [Three.Batch.Dense.finish_eq]
    rfl
  have base : z.1.one.chosen = (UnitPhase.first A).2 := by
    unfold z priced
    rw [UnitBatch.Dense.finish_eq]
    exact (UnitBatch.finish_spec p R hq A hb).1.eq_first
  have h := Three.Batch.openBoth_spec p R hq A hb
  dsimp only at h
  rw [← agree,← base] at h
  obtain ⟨⟨pre,seg,last⟩,rd,⟨hh,good⟩,cnt,dist,cost⟩ := h
  obtain ⟨val,l,run,paid,m⟩ := monitored_spec (f := longLayer r-2) seed hu rate pos w ad
    hh good rd le_rfl (by unfold longLayer; omega)
  have full := seg.join run
  have acct : Account z.1.run (longLayer r-2) (lengths ∅ (pre ++ l)) :=
    paid.prefixing (fun _ => Route.lengths_prefix last)
  have trace : Aligned n r B δ z.2 (lengths ∅ (pre ++ l)) (pre ++ l).length 2
      (longLayer r-2) :=
    m.prefixing (by simp) (fun _ => Route.lengths_prefix last)
  have capacity : (pre ++ l).length ≤ r := by
    have bound : 2 * ((∅ : Selection n).card + (pre ++ l).length) ≤ r := full.capacity
    omega
  exact ⟨run.optimal,val,⟨pre ++ l,full,acct,acct.events ad cost,trace⟩,
    trace.total ad.1 pos capacity (full.deficit (comparison A)),
    trace.repair_bound ad.1 pos capacity (full.deficit (comparison A)),
    cnt,dist,cost⟩

theorem priced_uniform (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k) (C : ℝ)
      (u v : ℕ) (hu : 2 ≤ u) (seed : Rect.Seed F u v) (B : ℝ),
    0 < C ∧ 0 < B ∧
    ∀ r n : ℕ, ∀ A : PairMatrix F r n, ∀ ha : Admissible A, ∀ rule : Rule F n r,
      OnWalls A rule →
      let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
      let z := priced p R hq seed hu rule A
      Measured A B δ z ∧
      (z.1.one.work:ℝ) ≤ C * (↑(n*2):ℝ) * r * Real.sqrt r * (r:ℝ)^δ ∧
      z.1.one.flushes = 2*z.1.one.chosen.card / rootUp r + 1 := by
  obtain ⟨q,k,hq,R,C,hc,cost⟩ := UnitBatch.Dense.uniform F hδ
  obtain ⟨u,v,hu,seed,B,hb,rate⟩ := rate_exists F hδ
  refine ⟨q,k,hq,R,C,u,v,hu,seed,B,hc,hb,?_⟩
  intro r n A ha rule w p z
  obtain ⟨_,_,f,work⟩ := cost r n A ha
  exact ⟨priced_spec p R hq seed hu rate hb ha w (Nat.succ_pos _),work,f⟩

end UMP.HI.Face.Stair.Logged
