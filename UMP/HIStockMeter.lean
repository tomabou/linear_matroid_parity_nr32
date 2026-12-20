import UMP.HIStock
import UMP.HIExecute

/-!
# The measured padded search needs no storage hypotheses

The numerical execution, pair-test budget and pause certificate
are unchanged by the pool invariant. Project the positive result
back to the caller's original predicate.
-/

namespace UMP.HI.Reverse
open Dictionary Augment Cover

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ}
  {A : PairMatrix F r n} {s : UMP.Selection n}

theorem metered_auto (hs : Independent A s)
    {P : State (Vertex n r (N+1)) F → Prop}
    (tree : (setup s (Blocks.active A s) N).SearchTree P)
    (forked : (setup s (Blocks.active A s) N).Forked P)
    (ok : P ((setup s (Blocks.active A s) N).start (chartAt A s N)))
    (k : ℕ) :
    let c := setup s (Blocks.active A s) N
    let z := execute A s N k
    z.1 = c.before (chartAt A s N) k ∧ z.2 ≤ 3*(2*n)*r ∧
      Ensures (Pause A s N k) (c.model.Hit P) z.1 := by
  obtain ⟨tr,fr,ini,stock,pool⟩ := stocked tree forked ok
  obtain ⟨val,cost,result⟩ := metered hs tr fr ini stock pool k
  refine ⟨val,cost,?_⟩
  cases e : (execute A s N k).1 with
  | done t => rwa [e] at result
  | hit t j x y =>
    rw [e] at result
    exact Config.stocked_hit result

end UMP.HI.Reverse
