import UMP.HIHint
import UMP.HIStockSimple
import UMP.HIConstructQuiet

/-!
# Skip the entire empty layer after a certified pause

The guarded solver verifies proposals even if the tree invariant is
unavailable. This alternate pass, under the remaining tree hypotheses,
uses the same numerical execution to skip even the representative scan
on a negative outcome. Both control paths use exactly one HI invocation.
-/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r a : ℕ}
  {A : PairMatrix F r n} {s : UMP.Selection n}

def fastStep (A : PairMatrix F r n) (a : ℕ) (s : UMP.Selection n) :=
  let z := execute A s (2*n+r) (a+1)
  match z.1 with
  | .done _ => (([],s),z.2)
  | .hit t k x y =>
    let v := if k = a then some (s ∆ UMP.Reserve.names (t.path x ++ t.path y)) else none
    (UMP.Reserve.consume A a s (v.filter (UMP.Reserve.check A s a)),z.2)

theorem fastStep_spec (ha : 1 ≤ a) (hs : Ready A a s)
    {P : State (Vertex n r (2*n+r+1)) F → Prop}
    (tree : (setup s (Blocks.active A s) (2*n+r)).SearchTree P)
    (simple : ∀ t, P t → SimplePaths t)
    (ok : P ((setup s (Blocks.active A s) (2*n+r)).start (chartAt A s (2*n+r)))) :
    let z := fastStep A a s
    Segment A s (a+1) z.1 ∧ z.2 ≤ 3*(2*n)*r := by
  obtain ⟨_,hc,he⟩ := metered_simple hs.1 tree simple ok (a+1)
  dsimp only [fastStep]
  cases h : (execute A s (2*n+r) (a+1)).1 with
  | done t =>
    rw [h] at he
    have hnext : Ready A (a+1) s := (show Pause A s (2*n+r) (a+1) t from he).2.2.2.2
    exact ⟨⟨hnext,rfl,fun h => h⟩,hc⟩
  | hit t k x y =>
    have hr := UMP.Reserve.guided_spec ha hs
    simp only [UMP.Reserve.guided,UMP.Reserve.hint,UMP.Reserve.proposal,h] at hr
    exact ⟨hr,hc⟩

/-- No retirement, naming, pool, width, or explicit stop hypothesis. -/
theorem fastStep_of_invariant (ha : 1 ≤ a) (hs : Ready A a s)
    {P : State (Vertex n r (2*n+r+1)) F → Prop}
    (inv : (setup s (Blocks.active A s) (2*n+r)).Invariant P)
    (old : ∀ t, P t → (setup s (Blocks.active A s) (2*n+r)).Local t)
    (simple : ∀ t, P t → SimplePaths t)
    (bud : ∀ ⦃t x y f⦄, P t → t.fork x y = some f →
      (setup s (Blocks.active A s) (2*n+r)).Route t x y f →
        f.left ≠ f.right → Inherit t f)
    (ok : P ((setup s (Blocks.active A s) (2*n+r)).start (chartAt A s (2*n+r)))) :
    let z := fastStep A a s
    Segment A s (a+1) z.1 ∧ z.2 ≤ 3*(2*n)*r :=
  fastStep_spec ha hs (inv.searchTree old bud)
    (fun t h => simple t h.1) ⟨ok,quiet_start _ _⟩

end UMP.HI.Reverse
