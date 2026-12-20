import UMP.CostCursorBuffered
import UMP.CostCursorPass

/-!
# A timestamp-preserving bridge for delayed column reads

The instrumented sweep is on the masked tiled device. The existing
read ledger uses the staged device. Their timestamps, including all
rejected queries, agree. Two delayed scalar slots per visit suffice
for the two-column snapshot. Cursors, retries, and lower calls keep
their own visits. This bound does not bill order construction, mask
refresh, factor construction, or writing the products back.
-/
namespace UMP.Root.UnitStep.Stack
open UMP.Cost.ChainPanel Finset
variable {R S T M : Type} [DecidableEq R]

namespace ScanCost

/-- Allocation of delayed reads to a complete visit profile. These are
upper bounds, not an assertion that a retry reads the panel again. -/
def bufferedAllowance (p : ℕ → ℕ) (t : ℕ) :=
  ∑ i ∈ range (t+1), (2*p i)*(4+8*(2*(after i).pending))

theorem bufferedAllowance_le (p q : ℕ → ℕ) (t : ℕ) :
    bufferedAllowance p t ≤ 16 * reads (fun i => p i + q i) t := by
  rw [bufferedAllowance,reads,mul_sum]
  refine sum_le_sum fun i _ => ?_
  nlinarith [Nat.zero_le (q i * (after i).pending)]

/-- At this level the copy occupies the initial filter visits only. -/
theorem copy_and_descend {F J : Type} [Field F] [Fintype R] [DecidableEq F]
    (s : Buffer R J F) {k : ℕ} (sync : s.Sync k)
    (i j : J) (xs : List R) (all : ∀ i, i ∈ xs)
    (q : Engine R S T) (state : Registry R S) :
    let w := (q.step xs s.read).ask i j state
    let p := bufferedColumns s i j xs
    ∃ rest, w.visits = xs.length + rest ∧
      p.2.2 + 2*rest*(4+8*(2*(after k).pending)) =
        2*w.visits*(4+8*(2*(after k).pending)) := by
  intro w p
  have len : xs.length ≤ w.visits := by
    simp only [w,Engine.step,Stack.compare]
    split <;> dsimp <;> omega
  obtain ⟨rest,e⟩ := Nat.exists_eq_add_of_le len
  refine ⟨rest,e,?_⟩
  simp only [p,bufferedColumns_spec,columns_spec _ _ _ all,sync.2,e]
  ring

end ScanCost

namespace Masks
variable {d : Device R S T M} {event : M → R → R → T → S → Prop}
    {qs : List (R × R)} {m : M} {s : Registry R S} {z : Run R S T M}
    (c : Masks d event) (g : Stage d)

/-- The timestamp profiles agree pointwise, not just in their totals. -/
theorem demand_sweep (run : Audit d event qs m s z) (u : g.Store)
    (eq : g.get u = m) (h : c.H) (valid : c.valid m h) (gather : ℕ) :
    Stamp.demand (c.device g g.put) gather qs (u,h) s =
      Stamp.demand g.device gather qs u s := by
  induction run generalizing u h with
  | done => rfl
  | @miss i j qs m s z b opened failed _ ih =>
    have live : (c.device g g.put).snap (u,h) = d.snap m :=
      by simp only [device,eq,c.exactEngine _ _ valid]
    have raw : g.device.snap u = d.snap m := by rw [← eq]; rfl
    rw [Stamp.demand,Stamp.demand,live,raw,opened]
    rw [failed]
    exact congrArg (Stamp.prefixAdd b.visits) (ih u eq h valid)
  | @hit i j p qs m s z b opened passed _ saved _ ih =>
    have live : (c.device g g.put).snap (u,h) = d.snap m :=
      by simp only [device,eq,c.exactEngine _ _ valid]
    have raw : g.device.snap u = d.snap m := by rw [← eq]; rfl
    have after : g.get (g.put u i j p) = d.commit m i j p := by rw [g.update,eq]
    rw [Stamp.demand,Stamp.demand,live,raw,opened]
    rw [passed]
    have good : c.valid (d.commit m i j p) (c.refresh (g.get (g.put u i j p)) h) := by
      rw [after]
      exact c.next m h i j p _ valid saved
    exact congrArg (Stamp.prepend (b.visits+gather)) (ih _ after _ good)

end Masks

namespace Tower
variable {F : Type} [Field F] [DecidableEq F] {U : Type} (B : ℕ → Type)
    [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (order : ∀ j, List (B j))
    {q h : ℕ} (seed : Rect.Seed F q h) (hq : 2 ≤ q)

theorem cursor_buffered_le (k : ℕ) (covers : ∀ j, j ≤ k → ∀ u, u ∈ order j)
    (qs : List (B k × B k)) (m : (build F B x y order k).M) :
    let c := cursors F B x y order k
    let g := staged F B x y order k
    let d := c.device g (fastPut seed hq B x y order k)
    let u := (g.pack m,c.refresh m c.empty)
    let p := Stamp.demand d (gatherCost B k) qs u (id,d.init)
    let z := phase d qs u
    ScanCost.bufferedAllowance p z.pivots.length ≤
      16 * reads (loadLog F B x y order k qs m) z.pivots.length := by
  intro c g d u p z
  have run := observed_phase F B x y order k (fun j hj => covers j hj.le) qs m
  have eq : p = Stamp.demand g.device (gatherCost B k) qs (g.pack m) (id,g.device.init) := by
    unfold p d
    rw [fastPut_eq _ _ _ _ _ _ _ covers]
    exact c.demand_sweep g run _ (g.unpack m) _ (c.fresh m) _
  rw [eq]
  exact ScanCost.bufferedAllowance_le _ (maskLog F B x y order k qs m) _

end Tower
end UMP.Root.UnitStep.Stack

namespace UMP.HI.Face.Stair.Layout
open Root.UnitStep.Stack

variable {I F : Type} [Fintype I] [LinearOrder I] [Field F] [DecidableEq F]
    {n r q h : ℕ} {L : I → ℕ} {m : Menu I n}
    (seed : Rect.Seed F q h) (hq : 2 ≤ q)

/-- The same read charge recorded for a wall hit controls the delayed
two-column accesses of the masked device, also when there are no pivots. -/
theorem cursor_readCharge (start tip : I → ℕ) (a : ℕ) (Z : Finset (Fin r))
    (D : Matrix (Cell L m r) (Cell L m r) F) :
    let R := Band L m start tip a Z
    let o := bandOrder L m start tip a Z
    let b := bandStack F L m start tip a Z
    let c := Tower.cursors F R low high o (a+1)
    let g := Tower.staged F R low high o (a+1)
    let d := c.device g (Tower.fastPut seed hq R low high o (a+1))
    let t := b.load D fun _ => true
    let u := (g.pack t,c.refresh t c.empty)
    let qs := centralPairs L m start tip a Z
    let p := Stamp.demand d (Tower.gatherCost R (a+1)) qs u (id,d.init)
    ScanCost.bufferedAllowance p (phase d qs u).pivots.length ≤
      16 * readCharge seed hq start tip a Z D := by
  intro R o b c g d t u qs p
  have covers : ∀ j, j ≤ a+1 → ∀ i, i ∈ o j :=
    fun j _ => (bandOrder_spec _ _ _ _ _ _ j).2
  have he : (phase d qs u).pivots = (bandSweep start tip a Z D).pivots :=
    congrArg Run.pivots (Tower.cursor_run R low high o seed hq (a+1) covers qs t)
  have hp : (tiledSweep seed hq start tip a Z D).pivots = (phase d qs u).pivots :=
    (congrArg Run.pivots (tiledSweep_spec seed hq start tip a Z D).1).trans he.symm
  unfold readCharge
  dsimp only
  rw [hp]
  exact Tower.cursor_buffered_le R low high o seed hq (a+1) covers qs t

end UMP.HI.Face.Stair.Layout
