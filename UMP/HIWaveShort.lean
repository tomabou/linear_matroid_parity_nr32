import UMP.HIWaveTrace

/-! # A bounded number of productive short waves, then a certified freeze -/

namespace UMP.HI.Bulk
open Dictionary Config Cover Layers Reverse Adaptive
open Layered (cutoff)
variable {F : Type} [Field F] [DecidableEq F] {n r N j k a b f : ℕ} {s u v : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}


def dry (A : PairMatrix F r n) (u : UMP.Selection n) (k : ℕ) :=
  Independent A u ∧ ∃ t j x y, (execute A u (2*n+r) k).1 = .hit t j x y ∧
    (collect u t j x y).path = []

theorem dry.obstruction (h : dry A u k) :
    ∃ t j x y, (execute A u (2*n+r) k).1 = .hit t j x y ∧
      0 < t.used ∧ ¬ Independent A (project u t x y) ∧
      ∀ e ∈ grid u t, visible t e = true →
        ¬ (Gain A u (project u t e.1 e.2) ∧ distance u (project u t e.1 e.2) = 2*j+1) := by
  obtain ⟨hs,t,j,x,y,hit,empty⟩ := h
  obtain ⟨bad,used,all⟩ := collect_empty hs (Nat.le_add_right _ _) hit empty
  exact ⟨t,j,x,y,hit,used,bad,all⟩

omit [DecidableEq F] in
theorem Chain.last_mem {l : List (UMP.Selection n)} (h : Chain A j s l u) :
    u ∈ s :: l := by
  induction h with
  | nil => exact List.mem_cons_self
  | step _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

omit [DecidableEq F] in
theorem Chain.visited {l m : List (UMP.Selection n)} (h : Chain A j s l u)
    (hv : v ∈ u :: m) : v ∈ s :: (l ++ m) := by
  rcases List.mem_cons.mp hv with rfl|mem
  · exact List.mem_append_left _ h.last_mem
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ mem)

def early (A : PairMatrix F r n) (f : ℕ) : ℕ → UMP.Selection n → Report n
  | 0,s => liftTrace (shortRun A f 2 s) (some .exhausted)
  | b+1,s =>
    if f = 0 || skip r 2 s then halt s else
    let z := execute A s (2*n+r) (2+f)
    match z.1 with
    | .done _ => (halt s).add (restAt s) z.2 0
    | .hit t j x y =>
      let w := collect s t j x y
      let q := if w.path.isEmpty then liftTrace (shortRun A f 2 w.last) (some .stuck)
        else early A f b w.last
      q.add w z.2 1

structure Early (A : PairMatrix F r n) (s : UMP.Selection n) (f b : ℕ)
    (p : Report n) : Prop where
  segment : Segment A s (2+f) (p.path,p.answer)
  paid : Budget r p
  calls : p.runs ≤ f + b
  bound : ∀ [_inst : Fintype F], p.tests ≤ window (Fintype.card F) r f 2
  clean : p.fallback = none → p.tests = 0
  used : p.fallback = some .exhausted → b ≤ p.path.length
  blocked : p.fallback = some .stuck → ∃ u ∈ s :: p.path, dry A u (2+f)

theorem early_spec (hs : Ready A 2 s) (f b : ℕ) : Early A s f b (early A f b s) := by
  induction b generalizing s with
  | zero =>
    have h := short_spec f (by decide) hs
    exact ⟨h.segment,lift_budget h.measured _,h.count,h.bound,
      fun e => (by cases e),fun _ => Nat.zero_le _,fun e => (by cases e)⟩
  | succ b ih =>
    rw [early]
    split
    · next e =>
      have rd : Ready A (2+f) s := by
        simp only [Bool.or_eq_true,decide_eq_true_eq] at e
        rcases e with rfl|sk
        · exact hs
        · exact ⟨hs.1,fun u g => ((optimal_iff_no_gain hs.1).mp (hs.optimal sk) ⟨u,g⟩).elim⟩
      exact ⟨⟨rd,rfl,fun g => g⟩,halt_budget _,Nat.zero_le _,fun {_} => Nat.zero_le _,
        fun _ => rfl,fun e => (by cases e),fun e => (by cases e)⟩
    have cap := Nat.le_add_right (2*n) r
    have cost := (metered_input hs.1 cap (2+f)).2.1
    dsimp only
    cases hit : (execute A s (2*n+r) (2+f)).1 with
    | done t =>
      have rd := (pause_input hs.1 cap hit).2.2.2.2
      exact ⟨⟨rd,rfl,fun g => g⟩,(halt_budget _).pause cost _,by
        change 1 ≤ f + (b+1); omega,fun {_} => Nat.zero_le _,fun _ => rfl,
        fun e => (by cases e),fun e => (by cases e)⟩
    | hit t j x y =>
      let w := collect s t j x y
      have hw : Valid A j s (3*(2*n)*r+n+1) w := collect_spec hs.1 cap hit
      have rd := hw.steps.ready hs
      dsimp only
      split
      · next empty =>
        have h := short_spec f (by decide) rd
        refine ⟨hw.steps.attach h.segment,(lift_budget h.measured _).hit cost hw,
          Nat.succ_le_succ (h.count.trans (Nat.le_add_right _ _)),?_,
          fun e => (by cases e),fun e => (by cases e),?_⟩
        · intro inst
          exact (Nat.zero_add _).trans_le h.bound
        · intro _
          exact ⟨s,List.mem_cons_self,hs.1,t,j,x,y,hit,List.isEmpty_iff.mp empty⟩
      · next ne =>
        have h := ih rd
        refine ⟨hw.steps.attach h.segment,h.paid.hit cost hw,Nat.succ_le_succ h.calls,
          ?_,?_,?_,?_⟩
        · intro inst
          exact (Nat.zero_add _).trans_le h.bound
        · intro eq
          exact (Nat.zero_add _).trans (h.clean eq)
        · intro eq
          have non : 0 < w.path.length := List.length_pos_iff.mpr
            (fun e => ne (List.isEmpty_iff.mpr e))
          have := h.used eq
          change b+1 ≤ (w.path ++ (early A f b w.last).path).length
          rw [List.length_append]
          omega
        · intro eq
          obtain ⟨u,mem,stuck⟩ := h.blocked eq
          exact ⟨u,hw.steps.visited mem,stuck⟩

end UMP.HI.Bulk
