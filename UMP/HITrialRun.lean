import UMP.HIWaveShort

/-! # Repeated full HI waves with an explicit incomplete outcome

No enumeration is performed here. The only way the loop can report a
failure is by exhausting a wave with no gain at a visited selection.
-/

namespace UMP.HI.Trial
open Dictionary Config Cover Layers Reverse
variable {F : Type} [Field F] [DecidableEq F] {n r j f : ℕ} {s u : UMP.Selection n}
    {A : PairMatrix F r n}

open Bulk

def loop (A : PairMatrix F r n) : ℕ → UMP.Selection n → Bulk.Report n
  | 0,s => halt s
  | f+1,s =>
    let z := execute A s (2*n+r) (r/2)
    match z.1 with
    | .done _ => (halt s).add (restAt s) z.2 0
    | .hit t j x y =>
      let w := collect s t j x y
      let q := if w.path.isEmpty then
        liftTrace {Adaptive.stop s with recovery := some j} (some .stuck)
        else loop A f w.last
      q.add w z.2 1

structure Spec (A : PairMatrix F r n) (s : UMP.Selection n) (f : ℕ)
    (p : Bulk.Report n) : Prop where
  prefixRun : Segment A s 2 (p.path,p.answer)
  paid : Budget r p
  calls : p.runs ≤ f
  productive : p.runs ≤ p.path.length + 1
  visited : p.answer ∈ s :: p.path
  success : p.fallback = none → Optimal A p.answer
  failure : p.fallback ≠ none → dry A p.answer (r/2)
  ready : Ready A (max 2 (p.recovery.getD 2)) p.answer

theorem loop_spec (hs : Ready A 2 s) (fuel : r/2 < s.card + f) :
    Spec A s f (loop A f s) := by
  induction f generalizing s with
  | zero => have := hs.1.bound; omega
  | succ f ih =>
    rw [loop]
    dsimp only
    have cap := Nat.le_add_right (2*n) r
    have cost := (metered_input hs.1 cap (r/2)).2.1
    cases hit : (execute A s (2*n+r) (r/2)).1 with
    | done t =>
      have rd := (pause_input hs.1 cap hit).2.2.2.2
      have ho := rd.optimal (by simp only [skip,decide_eq_true_eq]; omega)
      exact ⟨⟨hs,rfl,fun g => g⟩,(halt_budget _).pause cost _,Nat.succ_le_succ (Nat.zero_le _),
        le_rfl,List.mem_cons_self,fun _ => ho,fun ne => (ne rfl).elim,hs⟩
    | hit t j x y =>
      let w := collect s t j x y
      have hw : Valid A j s (3*(2*n)*r+n+1) w := collect_spec hs.1 cap hit
      dsimp only
      split
      · next empty =>
        have e : w.path = [] := List.isEmpty_iff.mp empty
        have paid : Adaptive.Measured r {Adaptive.stop s with recovery := some j} :=
          Adaptive.measured_stop s
        refine ⟨?_,(lift_budget paid _).hit cost hw,
          Nat.succ_le_succ (Nat.zero_le _),Nat.succ_le_succ (Nat.zero_le _),List.mem_cons_self,(fun h => by cases h),
          fun _ => ⟨hs.1,t,j,x,y,hit,e⟩,Adaptive.advanceBound hs (hit_ready hs.1 cap hit).2⟩
        change Segment A s 2 (w.path ++ [],s)
        rw [e]
        exact ⟨hs,rfl,fun g => g⟩
      · next ne =>
        have pos : 0 < w.path.length := List.length_pos_iff.mpr
          (fun e => ne (List.isEmpty_iff.mpr e))
        have count : w.last.card = s.card + w.path.length := hw.steps.segment.count
        have h := ih (hw.steps.ready hs) (by omega)
        refine ⟨hw.steps.attach h.prefixRun,h.paid.hit cost hw,Nat.succ_le_succ h.calls,?_,
          hw.steps.visited h.visited,h.success,h.failure,h.ready⟩
        change (loop A f w.last).runs + 1 ≤ (w.path ++ (loop A f w.last).path).length + 1
        rw [List.length_append]
        have := h.productive
        omega

end UMP.HI.Trial
