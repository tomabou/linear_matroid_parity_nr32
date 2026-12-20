import UMP.HISearchRules

/-!
# Exact mass and side parity for every label, including retired ones
-/

namespace UMP.HI.Config
variable {V F : Type} {s t : State V F} {c : Config V} {d : Step2 V}
  {p : List V} {x y u : V} {k : ℕ}

def LevelOK (c : Config V) (z : V) (q : List V) :=
  Path.At c.real q (Path.level c.real q) ∧ (c.base z = true ↔ Path.level c.real q % 2 = 0)

def Levels (c : Config V) (s : State V F) :=
  ∀ z, s.labeled z = true → c.LevelOK z (s.path z)

theorem level_of_at (a : Path.At c.real p k) (side : c.base x = true ↔ k % 2 = 0) :
    c.LevelOK x p := by
  rw [LevelOK,a.level]
  exact ⟨a,side⟩

theorem Levels.color (a : c.Levels s) (z : V) (l : s.labeled z = true) :
    c.base z = true ↔ c.height s z % 2 = 0 := (a z l).2

theorem other_side (a : c.base x = true ↔ k % 2 = 0)
    (ne : c.base y ≠ c.base x) {m : ℕ} (opposite : (k+m)%2 = 1) :
    c.base y = true ↔ m%2 = 0 := by
  cases ex : c.base x <;> cases ey : c.base y <;> simp [ex,ey] at ne a ⊢ <;> omega

variable [DecidableEq V]

theorem Levels.lower (a : c.Levels s) (pre : Path.At c.real p k)
    (ry : c.real y = true) (rm : c.real (c.mate y) = true)
    (same : c.base (c.mate y) = c.base y) (side : c.base y = true ↔ (k+1)%2 = 0)
    (opt : Option V) : c.Levels (c.lower s p y opt) := by
  intro z hz
  simp only [Config.lower,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hz ⊢
  split
  · next e =>
    subst z
    exact level_of_at (pre.lower ry rm) (same ▸ side)
  split
  · next e =>
    rw [e.1]
    exact level_of_at (pre.lower rm ry) side
  · exact a _ (by tauto)

variable [Field F]

theorem Levels.pivot (a : c.Levels s) (m : c.Splice s d)
    (side : c.base d.tip = c.base d.c) : c.Levels (s.pivot d) := by
  intro z hz
  change c.LevelOK z (s.liftPath d z)
  unfold State.liftPath
  split
  · next e =>
    subst z
    exact level_of_at ((a _ m.anchor).1.tip m.bud m.tip) (side.symm ▸ (a _ m.anchor).2)
  · next ne =>
    have l : s.labeled z = true := by simpa [State.pivot,ne] using hz
    split
    · next hit =>
      apply level_of_at _ (a _ l).2
      apply Path.At.splice _ m.bud m.tip
      rw [← m.meet _ l hit]
      exact (a _ l).1
    · exact a _ l

variable [Fintype V] [DecidableEq F]

theorem Seed.levels {A : V → V → F} (a : c.Seed A) : c.Levels (c.start A) := by
  intro z hz
  refine ⟨a.table.mass z hz,?_⟩
  change c.base z = true ↔ c.height (c.start A) z % 2 = 0
  have mem : z ∈ c.roots := by simpa [Config.start] using hz
  rw [root_height mem,a.rows z mem]
  decide

theorem Levels.discover (a : c.Levels s) (loc : c.Local s) (sp : c.Space s)
    (line : c.Virgin s y) (lab : s.labeled u = true)
    (ry : c.real y = true) (rm : c.real (c.mate y) = true)
    (same : c.base (c.mate y) = c.base y) (edge : c.model.edge s u y = true) :
    c.Levels (c.discover s k u y (c.model.edge s u (c.mate y))) := by
  have pre := (a _ lab).1
  have side : c.base y = true ↔ (c.height s u + 1)%2 = 0 :=
    other_side (a.color _ lab) (loc.bi.flip (edge_iff.mp edge).symm) (by omega)
  have prep : c.Levels (c.prepare s u y) := a
  cases flag : c.model.edge s u (c.mate y) with
  | false => exact prep.lower pre ry rm same side none
  | true =>
    let d := c.make s u y (c.pair y)
    have data := immediate_data (k := k) (d := d) loc sp line rfl lab
      (edge_iff.mp edge) (edge_iff.mp flag)
    have b := data.extension.toSplice
    have step : c.Splice (c.prepare s u y) d := ⟨b.budget,b.anchor,b.fresh,b.bud,b.tip,b.meet⟩
    have pv := prep.pivot step (data.valid.sideT.trans data.valid.side.symm)
    exact pv.lower (pre.tip step.bud step.tip) ry rm same side (some d.tip)

end UMP.HI.Config
