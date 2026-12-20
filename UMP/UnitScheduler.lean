import UMP.UnitCells
import UMP.UnitHISkip

/-! # Active widths and stopping tests for the two stages of a round -/
namespace UMP.UnitSearch.Scope
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.Meter HI.Model
open UnitCost.HIFork Finset

variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {D : Scope V F} {m : Memory V F} {z : Ref V F} {k i h : ℕ}

def plan (ok : D.Valid) : Span.Prefix D.ref :=
  (hooks D.c).plan ((Recorder.actions D.c).plan (Config.layout ok.sorted).prefixPlan)

omit [DecidableEq F] in
theorem width_eq (rd : D.Match k m z) (j : ℕ) : m.desk.queue.width j = z.1.1.vl.size j := by
  rw [rd.fit.queue,Tape.width_eq]

theorem scanLower (ok : D.Valid) (le : k ≤ D.r) :
    Flow D.rules (D.At k (D.c.model.Ready D.P k)) (D.At k (D.c.model.Grown D.P k))
      (64*D.sizes k+64) (runLower D.layout k) (D.window.countLower (plan ok) k) := by
  have row (i : ℕ) (hi : i < Fintype.card V) :=
    (Flow.shortScan (d := D.rules) (fun j => D.At k (D.c.model.Growing D.P k i j))
      (fun _ => D.layout.limit k) (fun _ => (plan ok).size k)
      D.c.input.length ((plan ok).size k) 0
      (fun _ _ _ _ _ => by simp only [Input.limit,layout,List.size_toArray]; rfl)
      (fun _ _ => le_rfl)
      (fun _ hj => lower ok le hi hj)
      (fun _ _ _ _ g skip => ⟨g.1,skipLowerInner ok.inv (Config.layout ok.sorted).prefixPlan
        g.2 skip⟩)).post
      (K := D.At k (D.c.model.Growing D.P k (i+1) 0))
      (fun _ _ g => ⟨g.1,Model.Growing.endRow g.2⟩)
  have outer := (Flow.shortScan (d := D.rules) (fun i => D.At k (D.c.model.Growing D.P k i 0))
    (fun t => t.desk.queue.width k) (fun z => z.1.1.vl.size k)
    (Fintype.card V) (D.sizes k) 64
    (fun _ _ _ _ g => width_eq g.1 _) (fun _ b => b.2 k)
    (fun i hi => ((row i hi).weaken (v := 0) (by simp)).extra 64)
    (fun _ _ _ _ g skip => ⟨g.1,skipLowerOuter g.2 skip⟩)).extra 64
  unfold runLower
  rw [show D.layout.targets.size = D.c.input.length by simp [layout]]
  exact (outer.pre (I := _) (K := D.At k (D.c.model.Ready D.P k))
    (fun _ _ g => ⟨g.1,Model.Ready.start g.2⟩)).post
    (fun _ _ g => ⟨g.1,Model.Growing.finish g.2⟩)

theorem scanBucket (ok : D.Valid) (le : k ≤ D.r) (hk : k < h) (hh : h ≤ 2*k+1) :
    Flow D.rules (D.At k (D.c.model.Inspecting D.P k h 0 0))
      (D.At k (D.c.model.Inspecting D.P k (h+1) 0 0))
      (64*D.sizes h+64) (runBucket D.layout k h) (D.window.countBucket k h) := by
  have row (i : ℕ) (hi : i < Fintype.card V) :=
    (Flow.shortScan (d := D.rules) (fun j => D.At k (D.c.model.Inspecting D.P k h i j))
      (fun t => t.desk.queue.width (2*k+1-h)) (fun z => z.1.1.vl.size (2*k+1-h))
      (Fintype.card V) (D.sizes (2*k+1-h)) 0
      (fun _ _ _ _ g => width_eq g.1 _) (fun _ b => b.2 _)
      (fun _ hj => upper ok le hk hh hi hj)
      (fun _ _ _ _ g skip => ⟨g.1,skipUpperInner g.2 skip⟩)).post
      (K := D.At k (D.c.model.Inspecting D.P k h (i+1) 0))
      (fun _ _ g => ⟨g.1,Model.Inspecting.endRow g.2⟩)
  have outer := (Flow.shortScan (d := D.rules)
    (fun i => D.At k (D.c.model.Inspecting D.P k h i 0))
    (fun t => t.desk.queue.width h) (fun z => z.1.1.vl.size h)
    (Fintype.card V) (D.sizes h) 64
    (fun _ _ _ _ g => width_eq g.1 _) (fun _ b => b.2 h)
    (fun i hi => ((row i hi).weaken (v := 0) (by simp)).extra 64)
    (fun _ _ _ _ g skip => ⟨g.1,skipUpperOuter g.2 skip⟩)).extra 64
  exact outer.post (fun _ _ g => ⟨g.1,Model.Inspecting.endBucket g.2⟩)

def topCost (D : Scope V F) (k : ℕ) :=
  (∑ i ∈ range (k+1), (64*D.sizes (k+1+i)+64)) + 32*(k+2)

theorem scanUpper (ok : D.Valid) (le : k ≤ D.r) :
    Flow D.rules (D.At k (D.c.model.Grown D.P k))
      (D.At k (D.c.model.Ready D.P (k+1))) (topCost D k)
      (runUpper D.layout k) (D.window.countUpper k) := by
  have u := (Flow.fullScan (d := D.rules)
    (fun i => D.At k (D.c.model.Inspecting D.P k (k+1+i) 0 0))
    (fun i => 64*D.sizes (k+1+i)+64) (k+1)
    (fun i hi => scanBucket ok le (h := k+1+i) (by omega) (by omega))).extra (32*(k+2))
  exact (u.pre (K := D.At k (D.c.model.Grown D.P k))
    (fun _ _ g => ⟨g.1,Model.Grown.start g.2⟩)).post
    (fun _ _ g => ⟨g.1,Model.Inspecting.finish g.2⟩)

end UMP.UnitSearch.Scope
