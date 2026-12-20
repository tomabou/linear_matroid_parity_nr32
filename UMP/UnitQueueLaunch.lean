import UMP.UnitQueueScan
import UMP.UnitLaunch

/-! # Allocation and copying for the entire indexed level structure -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}


open HI HI.Meter HI.PhaseLink Dictionary
variable (a : Axis V m) [DecidableEq V] [Field F] [DecidableEq F]
    (p : Input V) (k : ℕ) (M : V → V → F)

theorem charge_queue (fee : ℕ) (le : 2*(2+96*p.conf.roots.length) ≤ fee) :
    let s := initial a p.conf M
    let z := full (round a p) k s
    ∃ b, Ledger a s.data z.1.state.data z.2 b ∧
      Clean a z.1.state.data ∧
      2*((Queues.start p.conf.roots).2 + b + Queues.credit z.1.state.data.queue) ≤
        (toll fee (run a p k M)).2 := by
  intro s z
  obtain ⟨b,h⟩ := Logged.full (round_log a p) k s (initial_clean a p.conf)
  have work : 2*(b + Queues.credit z.1.state.data.queue) ≤
      z.2 + 2*Queues.credit (Queues.start p.conf.roots).1 := h.work
  refine ⟨b,h,h.clean (initial_clean a p.conf),?_⟩
  have eq : (toll fee (run a p k M)).2 = z.2 + 32*(k+1) + fee := by
    change (mapScore (expose a) z).2 + 32*(k+1) + fee = _
    cases ez : z.1 <;> simp only [mapScore,ez]
  have init := (Queues.start_eq p.conf.roots).2
  rw [eq]
  omega

variable {n r : ℕ} {s : Selection n} {Z : Finset (Fin r)}

/-- This holds for any stored dictionary, also when no admissibility
or search invariant is supplied. -/
theorem launch_queue (T : Stored.Packed F s Z) (k : ℕ) :
    let N := 2*n+r
    let a := axis n r N
    let p := shape (bits s) (bits Z) N
    let t := initial a p.conf (load T (bits s) (bits Z) (hit_mem s) (hit_mem Z) N)
    let z := full (round a p) k t
    ∃ b, Ledger a t.data z.1.state.data z.2 b ∧
      Clean a z.1.state.data ∧
      2*((Queues.start p.conf.roots).2 + b + Queues.credit z.1.state.data.queue) ≤
        (launch T k).2 := by
  intro N a p t z
  refine charge_queue a p k _ (entryFee s Z N) ?_
  have roots : p.conf.roots.length ≤ r := by
    simp only [p,shape,options,List.length_map]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  unfold entryFee width
  omega

end UMP.UnitSearch.Direct
