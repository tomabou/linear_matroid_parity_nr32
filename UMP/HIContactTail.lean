import UMP.HIRecovery

/-! # Long exchanges with one full HI search per accepted gain -/

namespace UMP.HI.Adaptive
open Layers Candidates Dictionary Reverse
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r n a k : ℕ} {s : UMP.Selection n}
  {A : PairMatrix F r n}

/-- The first rejected projection ends the HI loop. The recovery scan
starts at the stronger of the two certified distance bounds. -/
def tailRun (A : PairMatrix F r n) (a : ℕ) : ℕ → UMP.Selection n → Trace n
  | 0,s => stop s
  | f+1,s =>
    if skip r a s then stop s else
    let z := execute A s (2*n+r) (r/2)
    match z.1 with
    | .done _ => (stop s).prepend [] z.2 0 0
    | .hit t j x y =>
      let v := s ∆ UMP.Reserve.names (t.path x ++ t.path y)
      let a₀ := validate s t v
      if a₀.1 then
        (tailRun A a f v).prepend [v] z.2 1 0 a₀.2
      else
        let b := max a j
        let q := recover A (r/2-b) b s
        ⟨q.answer.1,q.answer.2,1,z.2,1,q.calls,some b,a₀.2⟩

def RecoveryBound (q r a tests : ℕ) : Option ℕ → Prop
  | none => tests = 0
  | some b => a ≤ b ∧ tests ≤ window q r (r/2-b) b

structure TailSpec (A : PairMatrix F r n) (s : UMP.Selection n) (a : ℕ) (p : Trace n) : Prop where
  route : Route A s p.path p.answer
  measured : Measured r p
  count : p.runs ≤ p.path.length + 1
  clean : p.recovery = none → p.tests = 0
  bound : ∀ [_inst : Fintype F], RecoveryBound (Fintype.card F) r a p.tests p.recovery

omit [DecidableEq F] in
theorem stop_spec (ho : Optimal A s) : TailSpec A s a (stop s) :=
  ⟨finish ho,measured_stop _,Nat.zero_le _,fun _ => rfl,fun {_} => rfl⟩

theorem tail_spec (f : ℕ) (ha : 1 ≤ a) (hs : Ready A a s) (fuel : r/2 < s.card + f) :
    TailSpec A s a (tailRun A a f s) := by
  induction f generalizing s with
  | zero => have := hs.1.bound; omega
  | succ f ih =>
    rw [tailRun]
    split
    · next h => exact stop_spec (hs.optimal h)
    have cap : 2*n ≤ 2*n+r := Nat.le_add_right _ _
    have cost := (metered_input hs.1 cap (r/2)).2.1
    dsimp only
    cases hit : (execute A s (2*n+r) (r/2)).1 with
    | done t =>
      have ready := (pause_input hs.1 cap hit).2.2.2.2
      have ho := ready.optimal (by simp only [skip,decide_eq_true_eq]; omega)
      exact ⟨finish ho,(measured_stop _).add [] 0 cost (by decide),le_rfl,
        fun _ => rfl,fun {_} => rfl⟩
    | hit t j x y =>
      let v := s ∆ UMP.Reserve.names (t.path x ++ t.path y)
      have pay := validate_work hs.1 cap hit
      dsimp only
      split
      · next ok =>
        have g : Shortest A s v := hit_shortest hs.1 cap hit
          ((hit_check hs.1 cap hit).trans ((validate_eq hs.1 cap hit).symm.trans ok))
        have rd : Ready A a v :=
          ⟨g.1.1,fun _ h => (hs.2 _ g.1).trans (nondecreasing hs.1 g h)⟩
        have sub := ih rd (by rw [g.1.2]; omega)
        refine ⟨.advance hs.1 g sub.route,sub.measured.add [v] 0 cost le_rfl _
          (by rw [one_mul]; exact pay),?_,?_,?_⟩
        · simpa only [Trace.prepend,List.singleton_append,List.length_cons] using
            Nat.succ_le_succ sub.count
        · intro h
          exact (Nat.zero_add _).trans (sub.clean h)
        · intro inst
          dsimp only [Trace.prepend]
          rw [Nat.zero_add]
          exact sub.bound
      · have rd := advanceBound hs (hit_ready hs.1 cap hit).2
        have pos : 1 ≤ max a j := ha.trans (le_max_left _ _)
        refine ⟨recover_route _ pos rd (by omega),?_,Nat.succ_le_succ (Nat.zero_le _),?_,?_⟩
        · exact ⟨by simpa only [one_mul] using cost,le_rfl,
            by rw [one_mul]; exact pay⟩
        · intro h
          contradiction
        · intro inst
          exact ⟨le_max_left _ _,recover_tests _ pos rd⟩

end UMP.HI.Adaptive
