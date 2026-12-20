import UMP.ThreePanelFinish
import UMP.UnitBatch

/-!
# Opening both short layers from the original matrix

Feed the same packed table produced by the buffered unit pass to the
two-panel sweep. The unit prefix and the distance-three prefix are ghost
histories, not arguments of the program. The final output includes a
packed canonical fundamental table with its own surviving singletons.
-/

namespace UMP.Dictionary.Three.Batch
open Finset Augment

variable {F : Type} [Field F] [DecidableEq F] {r n q k b : ℕ}
  (p : Virtual.Plan r (n*2) b) (R : Rect.Seed F q k) (hq : 2 ≤ q)

def measured (A : PairMatrix F r n) : UnitBatch.Output F r n × Output F r n :=
  let z := UnitBatch.finish p R hq A
  (z,finish (Stored.unpack z.table))

def openBoth (A : PairMatrix F r n) : Output F r n :=
  (measured p R hq A).2

theorem measured_spec (A : PairMatrix F r n) (hb : 0 < b) {W : ℝ}
    (hw : Virtual.Buffer.Budget p R hq W) (hw0 : 0 ≤ W) :
    let (u,z) := measured p R hq A
    UnitBatch.Result A u ∧ Result A u.chosen u.active z ∧
    u.reads = 2*r*n + 2*(n*2)*u.chosen.card ∧
    u.probes ≤ 4*b*r*(n*2) ∧ u.flushes = 2*u.chosen.card / b + 1 ∧
    (u.products : ℝ) ≤ ((r:ℝ)/b + 1) * W ∧ z.visits ≤ 2*r + 4*n + 20*n*r := by
  obtain ⟨good,reads,probes,flushes,products⟩ := UnitBatch.finish_full p R hq A hb hw hw0
  have out := from_packed good.2.1 (UnitBatch.finish p R hq A).table good.2.2
  exact ⟨good,out,reads,probes,flushes,products,out.2.2.2.2.2⟩

private theorem first_end [Fintype F] (A : PairMatrix F r n) (xs : List (Fin n))
    (s : Selection n) :
    (s :: (UnitPhase.sweep A xs s).1).getLast? = some (UnitPhase.sweep A xs s).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [UnitPhase.sweep]
    split
    · dsimp only
      rw [List.getLast?_cons_cons]
      exact ih _
    · exact ih _

theorem openBoth_spec [Fintype F] (A : PairMatrix F r n) (hb : 0 < b) :
    let z := openBoth p R hq A
    (∃ l, Layers.Segment A ∅ 2 (l,z.chosen) ∧ (∅ :: l).getLast? = some z.chosen) ∧
    Layers.Ready A 2 z.chosen ∧
    (∃ h : Completed A z.chosen z.active, Stored.unpack z.table = fundamental h) ∧
    z.chosen.card = (UnitPhase.first A).2.card + z.hits ∧
    distance (UnitPhase.first A).2 z.chosen = 3*z.hits ∧
    z.visits ≤ 2*r + 4*n + 20*n*r := by
  let w := UnitBatch.finish p R hq A
  let z := openBoth p R hq A
  have good : UnitBatch.Result A w := UnitBatch.finish_spec p R hq A hb
  have out : Result A w.chosen w.active z := from_packed good.2.1 w.table good.2.2
  rw [good.1.eq_first] at out
  obtain ⟨⟨l,seg,len,term⟩,table,_,_,dist,cost⟩ := out
  have first := UnitPhase.sweep_spec (List.finRange n) (independent_empty A)
  change UnitPhase.Prefix _ _ _ (UnitPhase.first A).1 (UnitPhase.first A).2 at first
  have size : z.chosen.card = (UnitPhase.first A).2.card + l.length := seg.count
  refine ⟨⟨(UnitPhase.first A).1 ++ l,⟨seg.ready,?_,?_⟩,?_⟩,seg.ready,table,
    by rw [← len]; exact size,dist,cost⟩
  · rw [List.length_append,← add_assoc,← first.count]
    exact size
  · intro tail v rest
    rw [List.append_assoc]
    exact first.join (seg.join rest)
  · have e : (∅ :: (UnitPhase.first A).1).getLast? = some (UnitPhase.first A).2 :=
      first_end A _ _
    obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp e
    rw [← List.cons_append,hp,List.append_assoc,List.singleton_append,
      List.getLast?_append_of_ne_nil _ (by simp),term]

end UMP.Dictionary.Three.Batch
