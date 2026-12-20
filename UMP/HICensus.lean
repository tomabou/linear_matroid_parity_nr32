import UMP.HIHitShape

/-! # Classifying every vertex in a stored path at a contact -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {k m : ℕ} {x y z u : V} {f : Fork V}
    {P : State V F → Prop} {A : V → V → F}

def OnDummy (s : State V F) (x : V) :=
  ∃ e ∈ s.dummy, x = e.1 ∨ x = e.2

def Census (c : Config V) (s : State V F) :=
  (∀ x, s.labeled x = true → s.known x = false → x ∈ c.roots) ∧ ∀ x, s.known x = true → c.real x = true ∨ OnDummy s x

omit [Field F] [Fintype V] [DecidableEq F] in
theorem Census.install (h : c.Census s) (known : ∀ z ∈ f.arms, s.known z = true)
    (p : V → List V) (ret : Option (V × V)) :
    c.Census (s.install c (s.batch c f) p ret) := by
  refine ⟨?_,h.2⟩
  intro z lab out
  change s.known z = false at out
  simp only [State.install,Bool.or_eq_true,List.contains_iff_mem,State.batch_mem] at lab
  exact h.1 _ (lab.resolve_right fun m => by have := known _ m.1; simp_all) out

omit [Fintype V] [DecidableEq F] in
theorem Census.pivot (h : c.Census s) (d : Step2 V) : c.Census (s.pivot d) := by
  constructor
  · intro z l a
    simp only [State.pivot,Bool.or_eq_false_iff,Bool.or_eq_true] at l a
    exact h.1 z (l.resolve_right (by simp [a.2])) a.1.1
  · intro z a
    simp only [State.pivot,Bool.or_eq_true,beq_iff_eq] at a
    rcases a with (old|e)|e
    · rcases h.2 _ old with m|⟨p,mem,eq⟩
      · exact .inl m
      · exact .inr ⟨p,Finset.mem_insert_of_mem mem,eq⟩
    · exact .inr ⟨(d.tip,d.bud),Finset.mem_insert_self _ _,.inr e⟩
    · exact .inr ⟨(d.tip,d.bud),Finset.mem_insert_self _ _,.inl e⟩

omit [Field F] [Fintype V] [DecidableEq F] in
theorem Census.lower (h : c.Census s) (line : ∀ z, c.pair y z = true → s.known z = true)
    (p : List V) (opt : Option V) : c.Census (c.lower s p y opt) := by
  refine ⟨?_,h.2⟩
  intro z l out
  change s.known z = false at out
  simp only [Config.lower,Bool.or_eq_true,Bool.and_eq_true] at l
  apply h.1 z _ out
  rcases l with (hz|hz)|hz
  · exact hz
  · have := line z (Bool.or_eq_true _ _ |>.mpr (.inr hz))
    simp_all
  · have := line z (Bool.or_eq_true _ _ |>.mpr (.inl hz.1))
    simp_all

theorem BeforeStep.census (a : c.BeforeStep P) (step : c.model.Mutation P s k t)
    (p : Forest s) (h : c.Census s) : c.Census t := by
  have loc := a.table s ⟨step.ready.good,p.tracked.table⟩
  cases step with
  | @grow i j u y scan _ _ slot inp un edge =>
    obtain ⟨_,_,_,ry,rm⟩ := loc.virgin inp un
    have pre : c.Census (c.prepare s u y) := by
      constructor
      · exact fun z l out => h.1 z l (Bool.or_eq_false_iff.mp out).1
      · intro z hz
        simp only [prepare,pair,Bool.or_eq_true,beq_iff_eq] at hz
        rcases hz with m|rfl|rfl
        · exact h.2 _ m
        · exact .inl ry
        · exact .inl rm
    have line : ∀ z, c.pair y z = true → (c.prepare s u y).known z = true :=
      fun z e => by simp [prepare,e]
    change c.Census (c.discover s k u y _)
    unfold discover
    split
    · let d := c.make s u y (c.pair y)
      exact (pre.pivot d).lower (y := y) (fun z e => by simp [State.pivot,line z e])
        (s.path u ++ [d.bud,d.tip]) (some d.tip)
    · exact pre.lower line (s.path u) none
  | @blossom l i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (a.shape scan kh hh hi hj high low edge sep same).found
    have known : ∀ z ∈ f.arms, s.known z = true := fun z hz => r.known z (f.contains s hz)
    change c.Census (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      let d := c.step s f g
      exact (h.pivot d).install (f := f) (fun z hz => by simp [State.pivot,known z hz])
        ((s.pivot d).armsPath f x y) (some (g,d.bud))
    · rw [reuse_eq eq found]
      exact h.install known (s.armsPath f x y) none

theorem Bank.census (bank : c.Bank) (tr : c.Changes c.ChartSource (c.start A) m s) :
    c.Census s := by
  induction tr with
  | refl => constructor <;> simp [Config.start]
  | next _ step ih => exact bank.beforeChart.census step step.ready.good.2.2.1 ih

end UMP.HI.Config
