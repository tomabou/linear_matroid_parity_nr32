import UMP.CostCursorBand
import UMP.HIUndoRoot

/-!
# Measured comparisons on the actual tiled device with mask refresh

The comparisons below use current mask cursors and staged scalar reads.
They preserve all the tiled commits, pivot choices and refreshed masks.
The count here is the comparator component. Numerical maintenance and
the extra work per delayed read are separate components.
-/

namespace UMP.Root.UnitStep.Stack.Tower
open ScanCost

variable (F : Type) [Field F] [DecidableEq F] {U : Type}
    (B : ℕ → Type) [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (order : ∀ j, List (B j))

def maskedAsks : (k : ℕ) → (build F B x y order k).M → (cursors F B x y order k).H →
    Ask (B k) (build F B x y order k).S (build F B x y order k).T
  | 0 => fun m _ => ScanCost.source m
  | k+1 => fun m h =>
    ScanCost.step (maskedAsks k m.2 h.2)
      (((cursors F B x y order k).engine m.2 h.2).active) (order k) m.1

theorem maskedAsks_spec (covers : ∀ j, ∀ u, u ∈ order j)
    (k : ℕ) (m : (build F B x y order k).M) (h : (cursors F B x y order k).H) :
    Correct (maskedAsks F B x y order k m h) ((cursors F B x y order k).engine m h) := by
  induction k with
  | zero => exact source_spec m
  | succ k ih =>
    intro i j s
    exact step_spec (ih m.2 h.2) (covers k) m.1 i j s

end UMP.Root.UnitStep.Stack.Tower

namespace UMP.HI.Face.Stair.Layout
open Finset Root.UnitStep.Stack Root.UnitStep.Stack.ScanCost Shell.Chain

variable {I W F : Type} [Fintype I] [LinearOrder I] [Field F] [DecidableEq F]
    {n r a q h : ℕ} {L start tip : I → ℕ} {m : Menu I n}
    (seed : Rect.Seed F q h) (hq : 2 ≤ q)

private def finishWalk {R S T M : Type} (z : Run R S T M × ℕ)
    (read : List (Path R T) → M → Selection n × Finset (Fin r)) :
    Logged.Outcome n r × ℕ :=
  let u := read z.1.pivots z.1.table
  (⟨u.1,u.2,z.1.pivots.length,z.1.visits⟩,z.2)

private theorem finishWalk_spec {R S T M : Type} [DecidableEq R]
    {d : Device R S T M} {ask : M → Ask R S T} (ok : ∀ m, Correct (ask m) (d.snap m))
    {qs : List (R × R)} (pd : Private qs) (m : M)
    (read : List (Path R T) → M → Selection n × Finset (Fin r)) :
    let v := finishWalk (walk d ask qs m (id,d.init)) read
    let p := Logged.Pass.mk R S T M inferInstance d qs m read
    v.1 = p.run ∧ v.2 ≤ 180*p.run.visits + 68*qs.length + 1 := by
  obtain ⟨eq,le⟩ := walk_spec (m := m) (s := (id,d.init)) ok pd (fun _ _ _ => Iff.rfl)
  exact ⟨by dsimp only [finishWalk]; rw [eq]; rfl,le⟩

def measuredPass (B : Table I (W → F) F r) (x : I → Selection n → W → F)
    (L : I → ℕ) (m : Menu I n) (start tip : I → ℕ) (a : ℕ)
    (s : Selection n) (Z : Finset (Fin r)) : Logged.Outcome n r × ℕ :=
  let b := bandStack F L m start tip a Z
  let R := Band L m start tip a Z
  let o := bandOrder L m start tip a Z
  let w := Tower.staged F R low high o (a+1)
  let c := Tower.cursors F R low high o (a+1)
  let d := c.device w (Tower.fastPut seed hq R low high o (a+1))
  let t := b.load (table B x L m) fun _ => true
  let ask := fun z : w.Store × c.H => Tower.maskedAsks F R low high o (a+1) (w.get z.1) z.2
  finishWalk (walk d ask (centralPairs L m start tip a Z)
    (w.pack t,c.refresh t c.empty) (id,d.init)) (fun ps z => readStack s a b ps (w.get z.1))

theorem measuredPass_spec (B : Table I (W → F) F r) (x : I → Selection n → W → F)
    (L : I → ℕ) (m : Menu I n) (start tip : I → ℕ) (a : ℕ)
    (s : Selection n) (Z : Finset (Fin r)) :
    let z := measuredPass seed hq B x L m start tip a s Z
    let p := (cursorPass seed hq B x L m start tip a s Z).run
    z.1 = p ∧ z.2 ≤ 180*p.visits + 68*(centralPairs L m start tip a Z).length + 1 := by
  let b := bandStack F L m start tip a Z
  let R := Band L m start tip a Z
  let o := bandOrder L m start tip a Z
  let w := Tower.staged F R low high o (a+1)
  let c := Tower.cursors F R low high o (a+1)
  let d := c.device w (Tower.fastPut seed hq R low high o (a+1))
  let t := b.load (table B x L m) fun _ => true
  let ask := fun z : w.Store × c.H => Tower.maskedAsks F R low high o (a+1) (w.get z.1) z.2
  exact finishWalk_spec (d := d) (ask := ask)
    (fun z => Tower.maskedAsks_spec F R low high o
      (fun j => (bandOrder_spec _ _ _ _ _ _ j).2) (a+1) (w.get z.1) z.2)
    (private_central L m start tip a Z).1 (w.pack t,c.refresh t c.empty)
    (fun ps z => readStack s a b ps (w.get z.1))

end UMP.HI.Face.Stair.Layout

namespace UMP.HI.PhaseLink.Reduced.WallOutput
set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell.ChainWidth Face.Stair Face.Stair.Layout Root.UnitStep.Stack

variable {F : Type} [Field F] [DecidableEq F] {n r N j k u v : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {T : Stored.Packed F s Z} {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    (seed : Rect.Seed F u v) (hu : 2 ≤ u)

def frozenCompared (a : WallOutput s Z t j) (ready : State (Node n r N) F) :
    Logged.Outcome n r × ℕ :=
  letI := imposed (groupOrder s Z t j)
  let p := readPorts s Z t j
  let m := a.lists (readCutoff s Z t j)
  measuredPass seed hu (p.matrix (gradedForm s Z ready j [])) a.vector
    (ceiling m) (staged m) p.start (tipBit s Z t j) j s Z

theorem frozenCompared_eq (a : WallOutput s Z t j) (ready : State (Node n r N) F) :
    (a.frozenCompared seed hu ready).1 = (a.frozenTiled seed hu ready).run := by
  let := imposed (groupOrder s Z t j)
  exact (measuredPass_spec seed hu _ _ _ _ _ _ _ _ _).1

theorem Local.frozenCompared_le {a : WallOutput s Z t j}
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (ad : Admissible A) (w : a.Local (ds.map Step2.pivot)) :
    (a.frozenCompared seed hu (Schur.freeze s Z t j (ds.map Step2.pivot))).2 ≤ 138674*(n*r) := by
  let c := scheduleLog_contacts h good bound hit
  have levels := schedule_levels h good bound (scheduleLog_hit hit).1
  let m := a.lists (cutoff c)
  let := imposed (groupOrder s Z t j)
  have bases := w.bases c levels
  have reps := w.rays c
  let sites := bud_sites_general h good bound hit m
  have cap (i) : (ports c).start i + ceiling m i ≤ 2*j+1 :=
    (Nat.add_le_add_left (ceiling_le m i) _).trans (c.cutoff_cap i)
  let P := fun i => (Classical.choice (c.paid_side levels bases sites i true)).rescale
    (reps.extend i)
  let Q := fun i => (Classical.choice (c.paid_side levels bases sites i false)).rescale
    (reps.extend i)
  have bill := admissible_bill cap ad h.independent P Q Z
  have len := (private_central (ceiling m) (staged m) (ports c).start (tipBit s Z t j) j Z).2
  have num := (Nat.mul_le_mul_left 2 len).trans ((Tower.top_le _ j).trans bill)
  have ok := w.tiled_certified seed hu h good bound hit ad
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,vis⟩ := ok
  unfold frozenCompared
  rw [frozen_grade]
  unfold tiled at vis
  rw [readPorts_eq c,readCutoff_eq c] at vis ⊢
  refine (measuredPass_spec seed hu _ _ _ _ _ _ _ _ _).2.trans ?_
  have dim : r ≤ 2*n := by simpa [ad.2,Nat.mul_comm] using Matrix.rank_le_card_width A
  have pos := ad.1
  have hn : 0 < n := by omega
  have nr := Nat.mul_pos hn pos
  dsimp only [m] at num
  dsimp only at vis
  rw [Nat.mul_assoc 324,Nat.mul_assoc 2] at num vis
  omega

end UMP.HI.PhaseLink.Reduced.WallOutput
