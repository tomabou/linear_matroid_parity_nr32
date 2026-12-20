import UMP.HIPlain

/-! # Internal labels of a plain path and their pending children -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {k m : ℕ} {x y z u : V} {f : Fork V}
    {P : State V F → Prop} {A : V → V → F}

omit [DecidableEq F] [Fintype V] [DecidableEq V] in
theorem Plain.child (a : c.Plain s) (lab : s.labeled x = true)
    (mem : z ∈ s.path x) (lz : s.labeled z = true) (ne : z ≠ x) :
    c.height s z < c.height s x ∧
    (c.height s z + 1 = c.height s x → ¬ Adj s.A z x) ∧
    ∃ w ∈ s.path x, Pending s w ∧ s.parent w = z := by
  suffices ∀ d x, c.height s x ≤ d → s.labeled x = true → z ∈ s.path x → z ≠ x →
      c.height s z < c.height s x ∧
      (c.height s z + 1 = c.height s x → ¬ Adj s.A z x) ∧
      ∃ w ∈ s.path x, Pending s w ∧ s.parent w = z from this _ _ le_rfl lab mem ne
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro v bound lv m diff
    rcases a.2 v lv with base|⟨w,b,p,par,lb,path,lev,out⟩
    · simp [base.1,diff] at m
    rw [path] at m ⊢
    by_cases e : z = b
    · subst z
      exact ⟨by omega,fun _ => out,w,by simp,p,par⟩
    have nz : z ≠ w := fun he => Bool.noConfusion (lz.symm.trans (he ▸ p.2))
    have prior : z ∈ s.path b := by simpa [diff,nz] using m
    obtain ⟨lt,_,u,mu,pu,eu⟩ := ih (c.height s b) (by omega) b le_rfl lb prior e
    exact ⟨by omega,by intro; omega,u,List.mem_append_left _ mu,pu,eu⟩

omit [DecidableEq F] [Fintype V] [DecidableEq V] in
theorem Forest.parent_mem (p : Forest s) (entry : Entry s) (lab : s.labeled x = true)
    (mem : z ∈ s.path x) (lz : s.labeled z = false) :
    s.parent z ∈ s.path x ∧ s.parent z ≠ x := by
  have e := (p.walks.path _ lab).closed mem
  rw [p.tracked.names.waiting _ lz] at e
  refine ⟨e.2,?_⟩
  intro eq
  have pending : Pending s z := ⟨(p.tracked.table.paths _ _ mem).resolve_right
    (by simp [lz]),lz⟩
  obtain ⟨q,e⟩ := entry.path _ lab _ pending mem
  rw [eq] at e
  have := congrArg List.length e
  simp at this

end UMP.HI.Config
