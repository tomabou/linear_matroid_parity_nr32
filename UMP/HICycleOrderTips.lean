import UMP.HICycleOrderRotate

/-! # A tip not matched to its bud forces itself onto the neighbor's path

The invariant is stated for all labels, independently of which root
is eventually used. Once inserted, a tip is sealed in its block and
the required occurrence survives every later splice.
-/

namespace UMP.HI.Config
open Finset
variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F] [Fintype V]
    {c : Config V} {s : State V F} {k : ℕ} {x y z u v w : V}


def TipPaths (s : State V F) :=
  ∀ e ∈ s.dummy, s.labeled e.1 = true ∧ s.Sealed e.1 ∧
    ∀ z, Adj s.A e.1 z → z ≠ e.2 → s.labeled z = true ∧ e.1 ∈ s.path z

variable {t : State V F} {d : Step2 V}

omit [DecidableEq F] [Fintype V] [DecidableEq V] in
theorem TipPaths.same (h : TipPaths s) (same : t.A = s.A) (eq : t.dummy = s.dummy)
    (whole : ∀ i j, s.block i = s.block j → t.block i = t.block j)
    (paths : ∀ i, s.labeled i = true → t.labeled i = true ∧ t.path i = s.path i) :
    TipPaths t := by
  intro e m
  rw [eq] at m
  obtain ⟨l,sealed,mem⟩ := h e m
  refine ⟨(paths _ l).1,fun z a => whole _ _ (sealed _ (by rwa [← same])),?_⟩
  intro z a b
  rw [same] at a
  obtain ⟨lab,v⟩ := mem _ a b
  exact ⟨(paths _ lab).1,by rwa [(paths _ lab).2]⟩

omit [DecidableEq F] [Fintype V] [Field F] in
theorem Splice.keeps_path (sp : c.Splice s d) (l : s.labeled z = true) :
    s.path z ⊆ s.liftPath d z := by
  simp only [State.liftPath,ite_eq_right (sp.fresh _ l).2]
  split
  · next e =>
    intro v mv
    rw [sp.meet z l e,List.mem_append] at mv
    simp only [Path.splice,List.mem_append]
    tauto
  · exact List.Subset.refl _

omit [DecidableEq F] [Fintype V] [Field F] in
theorem lift_tip (h : d.inside z = true) (m : z ∈ s.path z) :
    d.tip ∈ s.liftPath d z := by
  have a := List.any_eq_true.mpr ⟨z,m,h⟩
  simp [State.liftPath,a,Path.splice]
  split <;> simp

omit [DecidableEq F] in
theorem TipPaths.pivot (h : TipPaths s) (sp : c.Splice s d) (v : d.Valid c.base s.A)
    (reg : s.Register t k d.inside d.bud) (matrix : t.A = d.after s.A)
    (dummy : t.dummy = insert (d.tip,d.bud) s.dummy)
    (keep : ∀ z, s.labeled z = true → t.path z = s.liftPath d z)
    (fresh : ∀ z, d.inside z = true → z ≠ d.bud → z ≠ d.tip → d.tip ∈ t.path z) :
    TipPaths t := by
  intro e m
  rw [dummy] at m
  rcases mem_insert.mp m with rfl|old
  · have inSide (z) (a : Adj t.A d.tip z) : d.inside z = true := by
      rw [matrix] at a
      exact Bool.eq_true_of_not_eq_false (fun n => v.no_tip n a)
    refine ⟨reg.assign _ v.t (fun eq => v.preserved.flip v.bud_tip
        (congrArg c.base eq.symm)),fun z a =>
        (reg.rewrite v.t).trans (reg.rewrite (inSide _ a)).symm,?_⟩
    intro z a b
    have inside := inSide _ a
    exact ⟨reg.assign _ inside b,fresh _ inside b (fun eq => v.preserved.flip
      (by rw [← matrix]; exact a) (congrArg c.base eq.symm))⟩
  · obtain ⟨l,sealed,mem⟩ := h e old
    have prev (z) (a : Adj t.A e.1 z) : Adj s.A e.1 z := by
      rw [matrix] at a
      exact (v.unchanged (sp.fresh _ l) (fun w nw => reg.whole _ _ (sealed w nw))).mp a
    refine ⟨reg.keep _ l,fun w a => Classical.byContradiction fun ne =>
      reg.apart ne (sealed _ (prev _ a)),?_⟩
    intro z a b
    obtain ⟨lab,mz⟩ := mem _ (prev _ a) b
    exact ⟨reg.keep _ lab,by rw [keep _ lab]; exact sp.keeps_path lab mz⟩

end UMP.HI.Config
