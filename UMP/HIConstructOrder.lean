import UMP.HIConstructRank

/-!
# The old order and the two ways of inserting a tip

Check the fields used by the SO1 and SO2 preservation lemmas on
the actual post-states. No assumption is made about the rank of any
position after the update.
-/

namespace UMP.HI.Config

variable {V F : Type} [DecidableEq V] [Field F] [Fintype V]
  {c : Config V} {s : State V F} {d : Step2 V} {k : ℕ} {x y : V} {f : Fork V}

theorem Splice.extend (h : c.Splice s d) :
    c.Extension s (c.insertArm s k x y f d) d := by
  refine ⟨h,Nat.le_add_right _ _,?_,?_⟩
  · intro z hz
    have lab : (s.pivot d).labeled z = true := by
      simpa [State.pivot] using hz
    exact congrArg (Path.level c.real) (State.install_old (c := c) (paths := (s.pivot d).armsPath f x y) (ret := some (d.g,d.bud)) (State.old_batch (c := c) (f := f) lab)).1
  · intro z hz
    have lab : (s.pivot d).labeled z = true := by
      simpa [State.pivot] using hz
    exact (State.install_old (c := c) (paths := (s.pivot d).armsPath f x y) (ret := some (d.g,d.bud)) (State.old_batch (c := c) (f := f) lab)).2

theorem Splice.step3 (h : c.Splice s d) :
    Model.Step3Local d (c.tree s) (c.tree (c.insertArm s k x y f d)) := by
  have ex := h.extend (k := k) (x := x) (y := y) (f := f)
  refine ⟨?_,h.fresh,?_,?_,?_,?_,?_,ex.keep,ex.after,ex.next⟩
  · intro z hz
    change (s.known z || z == d.bud || z == d.tip) = true at hz
    by_cases b : z = d.bud
    · exact .inr (.inl b)
    by_cases t : z = d.tip
    · exact .inr (.inr t)
    exact .inl ⟨⟨b,t⟩,by simpa [tree,b,t] using hz⟩
  · intro z hz _
    change (if z = d.bud ∨ z = d.tip then d.bud else s.upper z) = s.upper z
    simp [hz.1,hz.2]
  · change (if d.bud = d.bud ∨ d.bud = d.tip then d.bud else s.upper d.bud) = d.bud
    simp
  · change s.redirect d d.bud = d.c
    simp [State.redirect]
  · change s.redirect d d.tip = d.c
    simp [State.redirect]
  · intro z hz _
    change s.redirect d z = _
    simp [State.redirect,hz.1,hz.2,tree]
    rfl

variable [DecidableEq F]

theorem pair_iff {z : V} : c.pair y z = true ↔ (c.model (F := F)).line y z := by
  simp [pair,Model.line,model,interface]

/-- Local data of a newly discovered line from the old table. -/
structure Virgin (c : Config V) (s : State V F) (y : V) : Prop where
  fresh : ∀ z, (c.model (F := F)).line y z → s.known z = false ∧ s.labeled z = false

theorem Virgin.away (v : c.Virgin s y) {z : V} (hz : s.labeled z = true ∨ s.known z = true) :
    z ≠ y ∧ z ≠ c.mate y := by
  have no : ¬(c.model (F := F)).line y z := fun nz =>
    by obtain ⟨a,b⟩ := v.fresh z nz; simp [a,b] at hz
  exact not_or.mp no

theorem Virgin.plain (v : c.Virgin s y) (r : Bounded s) (root : s.labeled x = true) :
    Model.GrowRank (c.tree s) (c.tree (c.discover s k x y false))
      ((c.model (F := F)).line y) x := by
  refine ⟨root,?_,?_,?_,?_⟩
  · intro z nz
    obtain ⟨a,b⟩ := v.fresh z nz
    simp [tree,a,b]
  · intro z hz
    obtain ⟨a,b⟩ := v.away (.inr hz)
    simp [tree,discover,lower,prepare,pair,a,b]
  · intro z hz
    obtain ⟨a,b⟩ := v.away (.inr hz)
    simp [tree,discover,lower,prepare,pair,a,b]
  · intro u w hu hw le
    change c.rank _ _ ≤ c.rank _ _ at le ⊢
    have old := (rank_le (r u hu).le (r w hw).le).mp le
    obtain ⟨a,b⟩ := v.away (.inl hu)
    obtain ⟨d,e⟩ := v.away (.inl hw)
    simp only [discover,Bool.false_eq_true,lower,prepare,Option.isSome_none,a,b,d,e,
      rank,ite_eq_right,not_false_eq_true,false_and]
    exact (digit (Nat.le_succ_of_le (r _ hu).le) (Nat.le_succ_of_le (r _ hw).le)).mpr old

theorem Virgin.extend (v : c.Virgin s y) (h : c.Splice s d)
    (ot : d.tip ≠ y ∧ d.tip ≠ c.mate y) :
    c.Extension s (c.instant s k d.c y d) d := by
  have old : ∀ z, s.labeled z = true ∨ z = d.tip → z ≠ y ∧ z ≠ c.mate y := by
    rintro z (hz|rfl)
    · exact v.away (.inl hz)
    · exact ot
  refine ⟨h,Nat.le_add_right _ _,?_,?_⟩
  · intro z hz
    obtain ⟨a,b⟩ := old z hz
    simp [height,instant,lower,State.join,a,b]
    rfl
  · intro z hz
    obtain ⟨a,b⟩ := old z hz
    simp [instant,lower,State.join,a,b,State.pivot]
    rfl

theorem Virgin.immediate (v : c.Virgin s y) (h : c.Splice s d)
    (fresh : ∀ z, s.known z = true → d.old z)
    (line : ∀ z, (c.model (F := F)).line y z → d.old z)
    (mask : ∀ z, d.old z → (d.inside z = true ↔ (c.model (F := F)).line y z))
    (tin : d.inside d.tip = true) :
    (c.model (F := F)).ImmediateLocal (c.instant s k d.c y d) d (c.tree s)
      (c.tree (c.instant s k d.c y d)) ((c.model (F := F)).line y) := by
  have ex := v.extend (k := k) h
    ⟨(line y (.inl rfl)).2.symm,(line _ (.inr rfl)).2.symm⟩
  have prev : ∀ z, s.known z = true → c.pair y z = false := by
    intro z hz
    obtain ⟨a,b⟩ := v.away (.inr hz)
    simp [pair,a,b]
  refine ⟨⟨h.anchor,?_,?_,?_,ex.keep⟩,mask,?_,?_,?_,?_,?_,?_,?_,ex.after,ex.next⟩
  · intro z nz
    obtain ⟨a,b⟩ := v.fresh z nz
    simp [tree,a,b]
  · intro z hz
    have oz := fresh _ hz
    change (if z = d.bud ∨ z = d.tip then d.bud else (c.prepare s d.c y).upper z) = s.upper z
    simp [oz.1,oz.2,prepare,prev _ hz]
  · intro z hz
    have oz := fresh _ hz
    have out : d.inside z ≠ true := fun i =>
      Bool.noConfusion ((v.fresh z ((mask z oz).mp i)).1.symm.trans hz)
    change (c.prepare s d.c y).redirect d z = s.parent z
    simp [State.redirect,oz.1,oz.2,out,prepare,prev _ hz]
  · intro z hz
    exact hz.elim (h.fresh _) (fresh _)
  · intro z hz
    by_cases b : z = d.bud
    · exact .inr (.inl b)
    by_cases t : z = d.tip
    · exact .inr (.inr t)
    change (s.known z || c.pair y z || z == d.bud || z == d.tip) = true at hz
    exact .inl ⟨⟨b,t⟩,by simpa [tree,b,t,pair_iff (F := F)] using hz⟩
  · intro z nz
    have oz := line _ nz
    change (c.prepare s d.c y).redirect d z = d.tip
    simp [State.redirect,oz.1,oz.2,prepare,(mask _ oz).mpr nz,pair_iff.mpr nz]
  · intro z nz
    simp [model,interface,instant,State.join,(mask _ (line _ nz)).mpr nz,tin]
  · simp [tree,instant,State.join,lower,State.pivot]
  · simp [tree,instant,State.join,lower,State.pivot,State.redirect]
  · simp [tree,instant,State.join,lower,State.pivot,State.redirect]

end UMP.HI.Config
