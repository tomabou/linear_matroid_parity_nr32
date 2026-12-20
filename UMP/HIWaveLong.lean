import UMP.HIWaveShort

/-! # Reopen a full chart only after using all scanned positions -/

namespace UMP.HI.Bulk
open Dictionary Config Cover Layers Reverse Adaptive
open Layered (cutoff)
variable {F : Type} [Field F] [DecidableEq F] {n r N j k a b f : ℕ} {s u v : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}


def late (A : PairMatrix F r n) (a : ℕ) : ℕ → UMP.Selection n → Report n
  | 0,s => halt s
  | f+1,s =>
    if skip r a s then halt s else
    let z := execute A s (2*n+r) (r/2)
    match z.1 with
    | .done _ => (halt s).add (restAt s) z.2 0
    | .hit t j x y =>
      let w := collect s t j x y
      if w.path.isEmpty then
        let b := max a j
        let q := recover A (r/2-b) b s
        ⟨⟨q.answer.1,q.answer.2,1,z.2,1,q.calls,some b,w.work⟩,w.cells,none⟩
      else (late A a f w.last).add w z.2 1

structure Late (A : PairMatrix F r n) (s : UMP.Selection n) (a : ℕ) (p : Report n) : Prop where
  route : Route A s p.path p.answer
  paid : Budget r p
  calls : p.runs ≤ p.path.length + 1
  clean : p.recovery = none → p.tests = 0
  bound : ∀ [_inst : Fintype F], RecoveryBound (Fintype.card F) r a p.tests p.recovery
  blocked : p.recovery ≠ none → ∃ u ∈ s :: p.path, dry A u (r/2)

theorem immediate (h : Optimal A s) : Late A s a (halt s) :=
  ⟨finish h,halt_budget _,Nat.zero_le _,fun _ => rfl,fun {_} => rfl,fun ne => (ne rfl).elim⟩

theorem late_spec (f : ℕ) (ha : 1 ≤ a) (hs : Ready A a s) (fuel : r/2 < s.card + f) :
    Late A s a (late A a f s) := by
  induction f generalizing s with
  | zero => have := hs.1.bound; omega
  | succ f ih =>
    rw [late]
    split
    · next sk => exact immediate (hs.optimal sk)
    have cap := Nat.le_add_right (2*n) r
    have cost := (metered_input hs.1 cap (r/2)).2.1
    dsimp only
    cases hit : (execute A s (2*n+r) (r/2)).1 with
    | done t =>
      have rd := (pause_input hs.1 cap hit).2.2.2.2
      have ho := rd.optimal (by simp only [skip,decide_eq_true_eq]; omega)
      exact ⟨finish ho,(halt_budget _).pause cost _,le_rfl,fun _ => rfl,fun {_} => rfl,
        fun ne => (ne rfl).elim⟩
    | hit t j x y =>
      let w := collect s t j x y
      have hw : Valid A j s (3*(2*n)*r+n+1) w := collect_spec hs.1 cap hit
      dsimp only
      split
      · next empty =>
        have rd := advanceBound hs (hit_ready hs.1 cap hit).2
        have pos := ha.trans (le_max_left a j)
        refine ⟨recover_route _ pos rd (by omega),?_,Nat.succ_le_succ (Nat.zero_le _),
          fun e => (by cases e),?_,fun _ => ⟨s,List.mem_cons_self,hs.1,t,j,x,y,hit,
            List.isEmpty_iff.mp empty⟩⟩
        · exact ⟨by rw [show (1:ℕ) * (3*(2*n)*r) = _ from one_mul _]; exact cost,le_rfl,
            hw.size.trans_eq (one_mul _).symm,hw.bound⟩
        · intro inst
          exact ⟨le_max_left _ _,recover_tests _ pos rd⟩
      · next ne =>
        have non : 0 < w.path.length := List.length_pos_iff.mpr
          (fun e => ne (List.isEmpty_iff.mpr e))
        have size : w.last.card = s.card + w.path.length := hw.steps.segment.count
        have h := ih (hw.steps.ready hs) (by omega)
        refine ⟨hw.steps.segment.join h.route,h.paid.hit cost hw,?_,?_,?_,?_⟩
        · change (late A a f w.last).runs + 1 ≤ (w.path ++ (late A a f w.last).path).length + 1
          rw [List.length_append]
          have := h.calls
          omega
        · intro eq
          exact (Nat.zero_add _).trans (h.clean eq)
        · intro inst
          simp only [Report.add,Trace.prepend,Nat.zero_add]
          exact h.bound
        · intro bad
          obtain ⟨u,mem,stuck⟩ := h.blocked bad
          exact ⟨u,hw.steps.visited mem,stuck⟩

end UMP.HI.Bulk
