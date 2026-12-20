import UMP.HIShortSweep

/-! # An optimal route with a single ledger for HI probes and representative tests -/

namespace UMP.HI.Adaptive
open Layers Candidates Dictionary Reverse
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r n a k : ℕ} {s : UMP.Selection n}
  {A : PairMatrix F r n}

open Layered (cutoff)

def layered (A : PairMatrix F r n) (s : UMP.Selection n) :=
  let p := shortRun A (cutoff r-2) 2 s
  p.thenRun (tailRun A (cutoff r) (r/2+1) p.answer)

def recoveryCost (q r : ℕ) : Option ℕ → ℕ
  | none => 0
  | some b => window q r (r/2-b) b
def runLimit (r : ℕ) := cutoff r - 2 + r.sqrt + 1


structure Spec (A : PairMatrix F r n) (s : UMP.Selection n) (b : ℕ) (p : Trace n) : Prop where
  route : Route A s p.path p.answer
  measured : Measured r p
  count : p.runs ≤ runLimit r + b
  clean : p.contacts = 0 ∧ p.recovery = none → p.tests = 0
  bound : ∀ [_inst : Fintype F], p.tests ≤ window (Fintype.card F) r (cutoff r-2) 2 +
    recoveryCost (Fintype.card F) r p.recovery

theorem layered_spec (hs : Ready A 2 s) : Spec A s 0 (layered A s) := by
  let p := shortRun A (cutoff r-2) 2 s
  let q := tailRun A (cutoff r) (r/2+1) p.answer
  have hp : ShortSpec A s 2 (cutoff r-2) p :=
    short_spec _ (by decide) hs
  have ready : Ready A (cutoff r) p.answer := by
    have rd := hp.segment.ready
    rw [show 2+(cutoff r-2) = cutoff r by unfold cutoff; omega] at rd
    exact rd
  have hq : TailSpec A p.answer (cutoff r) q :=
    tail_spec _ (by unfold cutoff; omega) ready (by omega)
  have bound := UMP.Reserve.tail_bound ready hq.route
  refine ⟨hp.segment.join hq.route,hp.measured.join hq.measured,?_,?_,?_⟩
  · change p.runs + q.runs ≤ runLimit r
    have := hp.count
    have := hq.count
    unfold runLimit
    omega
  · rintro ⟨h,clean⟩
    change p.contacts + q.contacts = 0 at h
    exact Nat.add_eq_zero_iff.mpr ⟨hp.clean (by omega),hq.clean clean⟩
  · intro inst
    apply Nat.add_le_add hp.bound
    change q.tests ≤ recoveryCost (Fintype.card F) r q.recovery
    have h := hq.bound (_inst := inst)
    cases e : q.recovery with
    | none => exact (hq.clean e).le
    | some b => rw [e] at h; exact h.2

end UMP.HI.Adaptive
