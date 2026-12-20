import UMP.HILayeredRun

/-! # Direct shortest gains before opening any representative scan -/

namespace UMP.HI.Adaptive
open Layers Candidates Dictionary Reverse
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r n b : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n}
open Layered (cutoff)

/-- Spend at most b full searches on immediate improvements. A failed
rank test returns the unchanged independent selection to the layer sweep. -/
def direct (A : PairMatrix F r n) : ℕ → UMP.Selection n → Trace n
  | 0,s => layered A s
  | b+1,s =>
    if skip r 2 s then stop s else
    let z := execute A s (2*n+r) (r/2)
    match z.1 with
    | .done _ => (stop s).prepend [] z.2 0 0
    | .hit t _ x y =>
      let v := s ∆ UMP.Reserve.names (t.path x ++ t.path y)
      let a₀ := validate s t v
      if a₀.1 then (direct A b v).prepend [v] z.2 1 0 a₀.2
      else (layered A s).prepend [] z.2 1 0 a₀.2

def Rejected (A : PairMatrix F r n) (s : UMP.Selection n) :=
  Ready A 2 s ∧ ∃ t j x y, (execute A s (2*n+r) (r/2)).1 = .hit t j x y ∧
    ¬ Independent A (s ∆ UMP.Reserve.names (t.path x ++ t.path y))

/-- Either the direct prefix used its budget, or a rejection occurred on
the route, or the whole run finished with one contact per gain. -/
def Outcome (A : PairMatrix F r n) (s : UMP.Selection n) (b : ℕ) (p : Trace n) :=
  b ≤ p.path.length ∨ (∃ u ∈ s :: p.path, Rejected A u) ∨
    (p.tests = 0 ∧ p.recovery = none ∧ p.runs ≤ p.path.length + 1 ∧ p.contacts = p.path.length)

omit [DecidableEq F] in
theorem Spec.hit {p : Trace n} {ticks : ℕ} {v : UMP.Selection n}
    (h : Spec A v b p) (l : List (UMP.Selection n)) (cost : ticks ≤ 3*(2*n)*r)
    {fee : ℕ} (pay : fee ≤ gaussianLimit r n) (route : Route A s (l ++ p.path) p.answer) :
    Spec A s (b+1) (p.prepend l ticks 1 0 fee) := by
  refine ⟨route,h.measured.add _ _ cost le_rfl fee (by rwa [one_mul]),?_,?_,?_⟩
  · change p.runs + 1 ≤ runLimit r + (b+1)
    have := h.count
    omega
  · simp [Trace.prepend]
  · intro inst
    simpa only [Trace.prepend,Nat.zero_add] using h.bound (_inst := inst)

theorem direct_spec (b : ℕ) (hs : Ready A 2 s) :
    let p := direct A b s
    Spec A s b p ∧ Outcome A s b p := by
  induction b generalizing s with
  | zero => exact ⟨layered_spec hs,.inl (Nat.zero_le _)⟩
  | succ b ih =>
    rw [direct]
    split
    · next h =>
      exact ⟨⟨finish (hs.optimal h),measured_stop _,Nat.zero_le _,fun _ => rfl,
        fun {_} => Nat.zero_le _⟩,.inr (.inr ⟨rfl,rfl,Nat.zero_le _,rfl⟩)⟩
    dsimp only
    have cap := Nat.le_add_right (2*n) r
    have cost := (metered_input hs.1 cap (r/2)).2.1
    cases e : (execute A s (2*n+r) (r/2)).1 with
    | done t =>
      have rd := (pause_input hs.1 cap e).2.2.2.2
      have ho := rd.optimal (by simp only [skip,decide_eq_true_eq]; omega)
      exact ⟨⟨finish ho,(measured_stop _).add [] 0 cost (by decide),by
        change 1 ≤ runLimit r + (b+1); omega,fun _ => rfl,
        fun {_} => Nat.zero_le _⟩,.inr (.inr ⟨rfl,rfl,le_rfl,rfl⟩)⟩
    | hit t j x y =>
      let v := s ∆ UMP.Reserve.names (t.path x ++ t.path y)
      have pay := validate_work hs.1 cap e
      dsimp only
      split
      · next ok =>
        have g : Shortest A s v := hit_shortest hs.1 cap e
          ((hit_check hs.1 cap e).trans ((validate_eq hs.1 cap e).symm.trans ok))
        have rd : Ready A 2 v :=
          ⟨g.1.1,fun _ h => (hs.2 _ g.1).trans (nondecreasing hs.1 g h)⟩
        obtain ⟨sub,out⟩ := ih rd
        refine ⟨sub.hit [v] cost pay (.advance hs.1 g sub.route),?_⟩
        rcases out with h|⟨u,mem,bad⟩|⟨clean,recov,runs,hits⟩
        · exact .inl (Nat.succ_le_succ h)
        · exact .inr (.inl ⟨u,List.mem_cons_of_mem _ mem,bad⟩)
        · right; right
          change (0 + (direct A b v).tests = 0 ∧ _)
          simp only [Trace.prepend,List.singleton_append,List.length_cons,Nat.zero_add]
          exact ⟨clean,recov,Nat.succ_le_succ runs,(Nat.add_comm _ _).trans (congrArg Nat.succ hits)⟩
      · next fail =>
        have prev := layered_spec hs
        have h := prev.hit [] cost pay prev.route
        refine ⟨⟨h.route,h.measured,h.count.trans (by omega),h.clean,h.bound⟩,?_⟩
        exact .inr (.inl ⟨s,List.mem_cons_self,hs,t,j,x,y,e,fun hi => fail ((validate_eq hs.1 cap e).trans (rankTest_iff.mpr hi))⟩)

end UMP.HI.Adaptive
