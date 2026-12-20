import UMP.UnitGuard
import UMP.UnitOutput
import UMP.CostHIMain

/-! # One run, including the scalar prelude and the actual output mask

The middle stage still has an event count. The result here is deliberately
separate from UnitCost.Target. In particular this file does not add any
opaque operation to UnitCost.Code.
-/
namespace UMP.Observed
open UnitCost UnitCost.Probe Virtual HI.Face.Stair.Logged.Compact

variable {F : Type} [Field F] [DecidableEq F] {r n q k u v : ℕ}

/-- Delay the general branch. A successful prelude does not run it.
The suffix returns its selected labels and its own event counter. -/
def dispatch (A : PairMatrix F r n) (more : Unit → Selection n × ℕ) : Array Bool × ℕ :=
  let j := pick.run A ()
  let g := finishNow.run A ((),j.1)
  if g.1 then
    let z := emit.run A j.1
    (z.1,j.2 + g.2 + 5 + z.2)
  else
    let z := more ()
    let b := writeSelection A z.1
    (b.1,j.2 + g.2 + 5 + b.2 + z.2)

theorem dispatch_spec (A : PairMatrix F r n) (more : Unit → Selection n × ℕ) :
    let z := dispatch A more
    let b := 2*(50 + n * (31 + r*102))
    z.1.size = n ∧
    ((¬ Hard A ∧ Optimal A (selected n z.1) ∧ z.2 ≤ b) ∨
     (Hard A ∧ selected n z.1 = (more ()).1 ∧ z.2 ≤ b + (more ()).2)) := by
  let j := pick.run A ()
  let g := finishNow.run A ((),j.1)
  have hc : j.2 ≤ 3 + n*(25 + r*102) := pick_le A
  have hg : g.2 ≤ 20 := (finish_spec A).1
  have ok : g.1 = false ↔ Hard A := (finish_spec A).2
  rw [Nat.mul_add] at hc
  dsimp only [dispatch]
  split
  · rename_i yes
    have early : ¬ Hard A := fun h => Bool.noConfusion (yes.symm.trans (ok.mpr h))
    obtain ⟨sz,_,le⟩ := emit_spec A j.1
    refine ⟨sz,.inl ⟨early,early_correct A early,?_⟩⟩
    change j.2 + g.2 + 5 + (emit.run A j.1).2 ≤ _
    rw [le, Nat.mul_add n]
    omega
  · rename_i no
    let z := more ()
    obtain ⟨size,work,mem⟩ := writeSelection_spec A z.1
    have card : z.1.card ≤ n := by simpa using Finset.card_le_univ z.1
    refine ⟨size,.inr ⟨ok.mp (Bool.eq_false_iff.mpr no),mem,?_⟩⟩
    change j.2 + g.2 + 5 + (writeSelection A z.1).2 + z.2 ≤ 2*(50 + n*(31+r*102)) + z.2
    rw [work,Nat.mul_add n]
    omega

def run (R : Rect.Seed F q k) (hq : 2 ≤ q) (seed : Rect.Seed F u v) (hu : 2 ≤ u)
    (A : PairMatrix F r n) (hr : 0 < r) : Array Bool × ℕ :=
  dispatch A fun _ =>
    let p := plan (n*2) hr (show 0 < rootUp r from Nat.succ_pos _)
    let z := onlineSolve seed hu p R hq A
    (z.1.1.1.1.run.suffixRun.last, onlineCost z)

/-- General inputs. The cost component is a sum of the specified counters
with scalar prelude, control and output costs. -/
theorem uniform (F : Type) [Field F] [Fintype F] [DecidableEq F] (ε : ℝ) (he : 0 < ε) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k)
      (u v : ℕ) (hu : 2 ≤ u) (seed : Rect.Seed F u v)
      (K : ℝ), 0 < K ∧
      ∀ r n : ℕ, ∀ A : PairMatrix F r n, ∀ ha : Admissible A,
        let z := run R hq seed hu A ha.1
        z.1.size = n ∧ Optimal A (selected n z.1) ∧
          (z.2:ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2 + ε) := by
  obtain ⟨q,k,hq,R,u,v,hu,seed,K,pos,h⟩ := online_uniform F ε he
  refine ⟨q,k,hq,R,u,v,hu,seed,200+K,by positivity,?_⟩
  intro r n A ha
  let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
  let y := onlineSolve seed hu p R hq A
  let more := fun _ : Unit => (y.1.1.1.1.run.suffixRun.last,onlineCost y)
  obtain ⟨size,branch⟩ := dispatch_spec A more
  refine ⟨size,?_⟩
  rw [add_mul,add_mul]
  have b := linear_absorb A ha (w := 50 + n * (31 + r*102)) le_rfl he
  have bb : (↑(2*(50 + n * (31 + r*102)) : ℕ):ℝ) ≤
      200 * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2 + ε) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith
  rcases branch with ⟨_,opt,le⟩|⟨_,out,le⟩
  · refine ⟨opt,?_⟩
    exact ((Nat.cast_le.mpr le).trans bb).trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨opt,_,amt⟩ := h r n A ha
    refine ⟨?_,?_⟩
    · change Optimal A (selected n (dispatch A more).1)
      rw [out]
      exact opt
    · have t := Nat.cast_le (α := ℝ) |>.mpr le
      rw [Nat.cast_add] at t
      exact t.trans (add_le_add bb amt)

end UMP.Observed
