import UMP.HIInputClosure

/-! # Integer path identities for arbitrary complementary endpoint weights -/

namespace UMP.HI.Config
variable {V F : Type}
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

variable {w : V → ℤ} {b : ℤ} {d : Step2 V}

/-- An original pair contributes b on the nonbasis side and -b on the basis side. -/
structure Weights (c : Config V) (w : V → ℤ) (b : ℤ) : Prop where
  dummy : ∀ x, c.real x = false → w x = 0
  line : ∀ x, c.real x = true → w x + w (c.mate x) = if c.base x then -b else b

def price (c : Config V) (b : ℤ) (x : V) : ℤ := if c.base x then 0 else b

def Balance (c : Config V) (s : State V F) (w : V → ℤ) (b : ℤ) :=
  ∀ x, s.labeled x = true → ((s.path x).map w).sum = c.price b x

theorem price_flip (op : c.base x ≠ c.base y) : c.price b x + c.price b y = b := by
  unfold price
  cases e : c.base x <;> cases f : c.base y <;> simp [e,f] at op ⊢

variable [DecidableEq V]

theorem Balance.lower (a : c.Balance s w b) (weights : c.Weights w b) {p : List V}
    (pre : (p.map w).sum = c.price b u) (ry : c.real y = true)
    (same : c.base (c.mate y) = c.base y) (op : c.base u ≠ c.base y)
    (opt : Option V) : c.Balance (c.lower s p y opt) w b := by
  have delta := weights.line _ ry
  have eq : c.price b u + (w y + w (c.mate y)) = c.price b y := by
    rw [delta]
    cases eu : c.base u <;> cases ey : c.base y <;> simp [price,eu,ey] at op ⊢
  intro z hz
  simp only [Config.lower,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hz ⊢
  split
  · next e =>
    subst z
    simpa [pre,price,same] using eq
  split
  · next e =>
    rw [e.1]
    simpa [pre,add_comm (w (c.mate y)) (w y)] using eq
  · exact a _ (by tauto)

variable [Field F]

theorem Balance.pivot (a : c.Balance s w b) (weights : c.Weights w b)
    (m : c.Splice s d) (side : c.base d.tip = c.base d.c) : c.Balance (s.pivot d) w b := by
  intro z hz
  have bud := weights.dummy _ m.bud
  have tip := weights.dummy _ m.tip
  change ((s.liftPath d z).map w).sum = _
  unfold State.liftPath
  split
  · next e =>
    subst z
    simp [bud,tip,a _ m.anchor,price,side]
  · next ne =>
    have l : s.labeled z = true := by simpa [State.pivot,ne] using hz
    split
    · next hit =>
      have eq := a z l
      conv at eq => lhs; rw [m.meet z l hit]
      simpa [Path.splice,bud,tip] using eq
    · exact a _ l

variable [Fintype V] [DecidableEq F]

omit [Fintype V] [DecidableEq F] in
theorem Seed.balance (seed : c.Seed A) (weights : c.Weights w b) :
    c.Balance (c.start A) w b := by
  intro z hz
  have mem : z ∈ c.roots := by simpa [Config.start] using hz
  simp [Config.start,mem,weights.dummy z (seed.singleton z mem),price,seed.rows z mem]

theorem Balance.discover (a : c.Balance s w b) (weights : c.Weights w b) (loc : c.Local s)
    (sp : c.Space s) (line : c.Virgin s y) (lab : s.labeled u = true)
    (ry : c.real y = true) (same : c.base (c.mate y) = c.base y)
    (edge : c.model.edge s u y = true) :
    c.Balance (c.discover s k u y (c.model.edge s u (c.mate y))) w b := by
  have op := loc.bi.flip (edge_iff.mp edge)
  have prep : c.Balance (c.prepare s u y) w b := a
  cases flag : c.model.edge s u (c.mate y) with
  | false => exact prep.lower weights (a _ lab) ry same op none
  | true =>
    let d := c.make s u y (c.pair y)
    have data := immediate_data (k := k) (d := d) loc sp line rfl lab
      (edge_iff.mp edge) (edge_iff.mp flag)
    have m := data.extension.toSplice
    have step : c.Splice (c.prepare s u y) d := ⟨m.budget,m.anchor,m.fresh,m.bud,m.tip,m.meet⟩
    have pv := prep.pivot weights step (data.valid.sideT.trans data.valid.side.symm)
    have pre : ((s.path u ++ [d.bud,d.tip]).map w).sum = c.price b u := by
      simp [weights.dummy _ m.bud,weights.dummy _ m.tip,a _ lab]
    exact pv.lower weights pre ry same op (some d.tip)

end UMP.HI.Config
