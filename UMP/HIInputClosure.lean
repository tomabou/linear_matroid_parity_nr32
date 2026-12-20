import UMP.HIStageClosure

/-!
# Measured partial HI search from the given matrix

The remaining input hypotheses are independence and the reserve size.
The test counter does not measure all arithmetic RAM instructions.
-/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers
variable {F : Type} [Field F] [DecidableEq F] {n r N a : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n}

theorem input_rankRules (hs : Independent A s) (bound : 2*n ≤ N) :
    (setup s (Blocks.active A s) N).RankRules (chartAt A s N) := by
  apply (seed (N := N) (Blocks.table A s)).rankRules (setup_bank bound)
  obtain ⟨h,_⟩ := Certified.table_spec hs
  change ∀ x y, Adj (chartAt A s N) x y → _
  rw [chartAt_eq h]
  exact support_padded h

theorem metered_input (hs : Independent A s) (bound : 2*n ≤ N) (k : ℕ) :
    let c := setup s (Blocks.active A s) N
    let P := c.History (chartAt A s N)
    let z := execute A s N k
    let t := z.1.state
    z.1 = c.before (chartAt A s N) k ∧ z.2 ≤ 3*(2*n)*r ∧
      c.Context P t ∧ c.Space t ∧
      (∃ m, c.Changes (c.Context P) (c.start (chartAt A s N)) m t ∧
        t.used ≤ m ∧ m + (c.inputBlocks t).card ≤ 2*n) ∧
      Ensures (Pause A s N k) (c.model.Hit (c.Context P)) z.1 :=
  metered_from_ranks hs bound (input_rankRules hs bound) k

theorem pause_input (hs : Independent A s) (bound : 2*n ≤ N) {k : ℕ}
    {t : State (Vertex n r (N+1)) F} (done : (execute A s N k).1 = .done t) :
    Pause A s N k t := by
  obtain ⟨_,_,_,_,_,result⟩ := metered_input hs bound k
  rw [done] at result
  exact result

theorem fastStep_input (ha : 1 ≤ a) (hs : Ready A a s) :
    let z := fastStep A a s
    Segment A s (a+1) z.1 ∧ z.2 ≤ 3*(2*n)*r :=
  fastStep_from_ranks ha hs (input_rankRules hs.1 (Nat.le_add_right _ _))

end UMP.HI.Reverse
