import UMP.HIBudSteps

/-!
# Simplicity of every path created by Grow and by the pivot splice

For a fresh pair, the inserted vertices occur nowhere on any labeled
path. The split of a crossing path uses the old anchor prefix.
-/

namespace UMP.HI.Config
variable {V F : Type} {s : State V F} {c : Config V} {a b : List V}
  {d : Step2 V} {x y z u v : V} {k : ℕ}

theorem nodup_pair (p : a.Nodup) (ne : x ≠ y)
    (fresh : ∀ z ∈ a, z ≠ x ∧ z ≠ y) : (a ++ [x,y]).Nodup := by
  rw [List.nodup_append]
  refine ⟨p,by simp [ne],?_⟩
  rintro z hz _ he rfl
  simp [(fresh z hz).1,(fresh z hz).2] at he

theorem nodup_splice (p : (a ++ b).Nodup) (ne : x ≠ y)
    (fresh : ∀ z ∈ a ++ b, z ≠ x ∧ z ≠ y) : (Path.splice a x y b).Nodup := by
  obtain ⟨pa,pb,ab⟩ := List.nodup_append.mp p
  refine List.nodup_append.mpr ⟨nodup_pair pa ne (fun _ h => fresh _ (List.mem_append_left _ h)),
    pb,?_⟩
  rintro z hz _ hb rfl
  rcases List.mem_append.mp hz with ha|h
  · exact ab z ha z hb rfl
  · have old := fresh _ (List.mem_append_right _ hb)
    simp [old.1,old.2] at h

variable [DecidableEq V] [Field F]

theorem SimplePaths.pivot (p : SimplePaths s) (splice : c.Splice s d)
    (ne : d.bud ≠ d.tip)
    (fresh : ∀ x, s.labeled x = true → ∀ z ∈ s.path x, d.old z) :
    SimplePaths (s.pivot d) := by
  intro z hz
  change (s.liftPath d z).Nodup
  unfold State.liftPath
  split
  · exact nodup_pair (p _ splice.anchor) ne (fresh _ splice.anchor)
  · next nz =>
    have lab : s.labeled z = true := by simpa [State.pivot,nz] using hz
    split
    · next hit =>
      have eq := splice.meet z lab hit
      apply nodup_splice _ ne
      · rw [← eq]
        exact fresh _ lab
      · rw [← eq]
        exact p _ lab
    · exact p _ lab

omit [Field F] in
theorem SimplePaths.lower (p : SimplePaths s) (ha : a.Nodup)
    (away : ∀ z ∈ a, z ≠ y ∧ z ≠ c.mate y) (ne : c.mate y ≠ y) (opt : Option V) :
    SimplePaths (c.lower s a y opt) := by
  intro z hz
  simp only [Config.lower,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hz ⊢
  split
  · exact nodup_pair ha ne.symm away
  split
  · exact nodup_pair ha ne (fun _ h => (away _ h).symm)
  · exact p _ (by tauto)

variable [Fintype V] [DecidableEq F]

theorem Local.fresh (h : c.Local s) (sp : c.Space s) {mask : V → Bool}
    (lab : s.labeled x = true) (hz : z ∈ s.path x) : (c.make s u y mask).old z :=
  sp.old (h.paths _ lab _ hz).symm

theorem SimplePaths.discover (p : SimplePaths s) (core : c.Local s) (sp : c.Space s)
    (line : c.Virgin s y) (ne : c.mate y ≠ y) (lab : s.labeled u = true)
    (edge : c.model.edge s u y = true) :
    SimplePaths (c.discover s k u y (c.model.edge s u (c.mate y))) := by
  have away : ∀ z ∈ s.path u, z ≠ y ∧ z ≠ c.mate y :=
    fun _ h => line.away (core.paths _ lab _ h).symm
  cases flag : c.model.edge s u (c.mate y) with
  | false =>
    have old : SimplePaths (c.prepare s u y) := p
    exact old.lower (p _ lab) away ne none
  | true =>
    let d := c.make s u y (c.pair y)
    have data := immediate_data (k := k) (d := d) core sp line rfl lab
      (edge_iff.mp edge) (edge_iff.mp flag)
    have diff : d.bud ≠ d.tip :=
      fun e => data.valid.preserved.flip data.valid.bud_tip (congrArg c.base e)
    have prev : SimplePaths ((c.prepare s u y).pivot d) :=
      p.pivot data.extension.toSplice diff (fun _ l _ m => core.fresh sp l m)
    have nd : (s.path u ++ [d.bud,d.tip]).Nodup :=
      nodup_pair (p _ lab) diff (fun _ m => core.fresh sp lab m)
    refine prev.lower nd ?_ ne (some d.tip)
    intro z hz
    rcases List.mem_append.mp hz with orig|fresh
    · exact away z orig
    have oy := data.valid.old_of_adj (edge_iff.mp edge).symm
    have om := data.valid.old_of_adj (edge_iff.mp flag).symm
    simp at fresh
    rcases fresh with rfl|rfl
    · exact ⟨oy.1.symm,om.1.symm⟩
    · exact ⟨oy.2.symm,om.2.symm⟩

end UMP.HI.Config
