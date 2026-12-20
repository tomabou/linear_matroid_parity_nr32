import UMP.HIStockGrow

/-!
# Numerical execution using simple labeled paths

A shared block with distinct final vertices is genuinely nontrivial.
This follows by induction from the actual suffix reversals, without
a separate assumption on the stored bud and tip of an inherited block.
-/

namespace UMP.HI.Reverse
open Dictionary Augment Cover Config

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ}
  {A : PairMatrix F r n} {s : UMP.Selection n}

theorem metered_simple (hs : Independent A s)
    {P : State (Vertex n r (N+1)) F → Prop}
    (tree : (setup s (Blocks.active A s) N).SearchTree P)
    (simple : ∀ t, P t → SimplePaths t)
    (ok : P ((setup s (Blocks.active A s) N).start (chartAt A s N)))
    (k : ℕ) :
    let c := setup s (Blocks.active A s) N
    let z := execute A s N k
    z.1 = c.before (chartAt A s N) k ∧ z.2 ≤ 3*(2*n)*r ∧
      Ensures (Pause A s N k) (c.model.Hit P) z.1 := by
  have tr := tree.with_exits simple
  have ex : ∀ t, P t ∧ Exits t → Exits t := fun _ h => h.2
  obtain ⟨val,cost,result⟩ := metered_auto hs (tr.with_defaults ex) (tr.forked ex)
    ⟨⟨ok,Exits.start _ _⟩,fun _ _ => rfl⟩ k
  refine ⟨val,cost,?_⟩
  cases e : (execute A s N k).1 with
  | done t => rwa [e] at result
  | hit t j x y =>
    rw [e] at result
    exact ⟨result.1.1.1,result.2⟩

end UMP.HI.Reverse
