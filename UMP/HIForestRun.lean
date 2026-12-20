import UMP.HIChangeTrace
import UMP.HIWalkSteps

/-!
# A measured partial search with no reserve or strict-arm hypotheses

GeometryLaw still requires Core and the geometry of a guarded contact.
This result accounts for pair tests and mutations within one partial
search. It gives no instruction bound for implementing these operations.
-/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers
variable {F : Type} [Field F] [DecidableEq F] {n r N a : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n}

theorem metered_forest (hs : Independent A s) (bound : 2*n ≤ N)
    {P : State (Vertex n r (N+1)) F → Prop}
    (law : (setup s (Blocks.active A s) N).GeometryLaw P)
    (ok : P ((setup s (Blocks.active A s) N).start (chartAt A s N))) (k : ℕ) :
    let c := setup s (Blocks.active A s) N
    let z := execute A s N k
    let t := z.1.state
    z.1 = c.before (chartAt A s N) k ∧ z.2 ≤ 3*(2*n)*r ∧
      Forest t ∧ c.Supply t ∧ c.Space t ∧
      (∃ m, c.Changes P (c.start (chartAt A s N)) m t ∧
        t.used ≤ m ∧ m + (c.inputBlocks t).card ≤ 2*n) ∧
      Ensures (Pause A s N k) (c.model.Hit P) z.1 := by
  let c := setup s (Blocks.active A s) N
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have inv := (law.recover (setup_bank bound) ne).withForest ne
  have start := setup_supply A s N
  obtain ⟨eq,cost,res⟩ := metered_from_arms hs inv Forest.low Forest.entries
    ⟨⟨ok,start⟩,.start _ _⟩ k
  have forest : Forest (execute A s N k).1.state := by
    rw [eq]
    exact (inv.finish ⟨⟨ok,start⟩,.start _ _⟩ k).2
  obtain ⟨sup,tr⟩ := execute_trace bound law ok k
  refine ⟨eq,cost,forest,sup,sup.space (setup_bank bound),tr,?_⟩
  cases e : (execute A s N k).1 with
  | done t => rwa [e] at res
  | hit t j x y =>
    rw [e] at res
    exact ⟨res.1.1.1,res.2⟩

theorem fastStep_of_search (ha : 1 ≤ a) (hs : Ready A a s)
    {P : State (Vertex n r (2*n+r+1)) F → Prop}
    (law : (setup s (Blocks.active A s) (2*n+r)).GeometryLaw P)
    (ok : P ((setup s (Blocks.active A s) (2*n+r)).start (chartAt A s (2*n+r)))) :
    let z := fastStep A a s
    Segment A s (a+1) z.1 ∧ z.2 ≤ 3*(2*n)*r := by
  let c := setup s (Blocks.active A s) (2*n+r)
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have inv := (law.recover (setup_bank (Nat.le_add_right _ _)) ne).withForest ne
  exact fastStep_from_arms ha hs inv Forest.low Forest.entries
    ⟨⟨ok,setup_supply _ _ _⟩,.start _ _⟩

end UMP.HI.Reverse
