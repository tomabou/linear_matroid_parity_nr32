import UMP.HIArmPartsTrace

/-!
# The exceptional higher-ranked member in an actual fragment

An exception is possible only in a three-vertex fragment created by an
immediate Grow. The exceptional middle vertex has degree one, even in
the full matrix. All subsequent pivots respect the block containing
that edge, so the full neighborhood persists unaltered.
-/

namespace UMP.HI.Config

variable {V F : Type} {s t : State V F} {x y z u g : V}
  {c : Config V} {f : Fork V} {d : Step2 V} {k : ℕ}

theorem ArmPart.new_rank [DecidableEq V] (p : Forest s) (l : s.labeled x = true)
    {retiring : Option (V × V)} (stop : ∀ g b, retiring = some (g,b) → x ≠ g)
    (eq : s.frag x = s.basic c retiring x) (m : y ∈ s.frag x) : c.rank s y ≤ c.rank s x := by
  let bad := fun y => !s.labeled y || decide (c.rank s x < c.rank s y)
  have ok : bad x = false := by simp [bad,l]
  have all := (arm_cut (p.simple _ l) (List.getLast?_eq_some_iff.mpr (p.walks.ends _ l)) ok).2.2.1
  rw [eq] at m
  have info : bad y = false := by
    apply all
    cases retiring with
    | none => exact m
    | some pair =>
      obtain ⟨g,b⟩ := pair
      simp only [State.basic,ite_eq_right (stop g b rfl)] at m
      exact m
  simp [bad] at info
  exact info.2

variable [Field F]

def ArmSeal (c : Config V) (s : State V F) (x : V) :=
  ∀ y ∈ s.frag x, c.rank s x < c.rank s y →
    ∃ v, s.frag x = [v,y,x] ∧ ∀ u, Adj s.A y u ↔ u = v

def ArmSeals (c : Config V) (s : State V F) :=
  ∀ x, s.labeled x = true → s.retired x = false → c.ArmSeal s x

theorem ArmSeal.single (eq : s.frag x = [x]) : c.ArmSeal s x := by
  intro y m lt
  rw [eq] at m
  exact (lt_irrefl _ ((List.mem_singleton.mp m) ▸ lt)).elim

theorem ArmSeal.no_exit (h : c.ArmSeal s x) (m : y ∈ s.frag x)
    (lt : c.rank s x < c.rank s y) (adj : Adj s.A y z) : z ∈ s.frag x := by
  obtain ⟨v,eq,only⟩ := h y m lt
  rw [eq,(only _).mp adj]
  exact List.mem_cons_self

theorem ArmSeal.move (h : c.ArmSeal s x) (part : c.ArmPart s x) (lx : s.labeled x = true)
    (eq : t.frag x = s.frag x) (keep : c.KeepsRanks s t)
    (save : ∀ y ∈ s.frag x, (∀ v, Adj s.A y v → v ∈ s.frag x) →
      ∀ v, Adj t.A y v ↔ Adj s.A y v) : c.ArmSeal t x := by
  intro y m lt
  rw [eq] at m ⊢
  have old : c.rank s x < c.rank s y := lt_of_not_ge fun le =>
    (not_le_of_gt lt) (keep y x (part.member m).1 lx le)
  obtain ⟨v,e,only⟩ := h y m old
  exact ⟨v,e,fun z => (save _ m (fun _ a => h.no_exit m old a) z).trans (only z)⟩

variable [DecidableEq V]

theorem ArmSeal.pivot (h : c.ArmSeal s x) (part : c.ArmPart s x) (lx : s.labeled x = true)
    (p : Forest s) (o : Origins s) (ext : c.Extension s t d) (valid : d.Valid c.base s.A)
    (whole : ∀ y z, s.block y = s.block z → d.inside y = d.inside z)
    (matrix : t.A = d.after s.A) (eq : t.frag x = s.frag x) : c.ArmSeal t x := by
  apply h.move part lx eq ext.keep
  intro y m confined z
  rw [matrix]
  exact valid.unchanged (ext.fresh _ (part.member m).1)
    (fun v e => whole _ _ ((part.block p o lx m).trans (part.block p o lx (confined v e)).symm))

theorem ArmSeal.fresh (p : Forest s) (l : s.labeled x = true)
    {retiring : Option (V × V)} (stop : ∀ g b, retiring = some (g,b) → x ≠ g)
    (eq : s.frag x = s.basic c retiring x) : c.ArmSeal s x :=
  fun _ m lt => (not_le_of_gt lt (ArmPart.new_rank p l stop eq m)).elim

variable [Fintype V]

theorem ArmSeals.reuse (h : c.ArmSeals s) (a : c.ArmParts s) (p : Forest s)
    (q : Forest (c.reuse s k x y f)) : c.ArmSeals (c.reuse s k x y f) := by
  let t := c.reuse s k x y f
  intro z l nr
  by_cases mem : z ∈ s.batch c f
  · apply ArmSeal.fresh (retiring := none) q l (by simp)
    change (if z ∈ s.batch c f then _ else _) = _
    rw [ite_eq_left mem]
    rfl
  have old : s.labeled z = true := by
    change (s.labeled z || (s.batch c f).contains z) = true at l
    simpa [mem] using l
  have stable (v : V) (lv : s.labeled v = true) :
      c.height t v = c.height s v ∧ t.pos v = s.pos v ∧ t.labeled v = true := by
    obtain ⟨path,pos⟩ := State.install_old (c := c) (paths := s.armsPath f x y)
      (ret := none) (State.old_batch (c := c) (f := f) lv)
    refine ⟨congrArg (Path.level c.real) path,pos,?_⟩
    change (s.labeled v || _) = true
    simp [lv]
  apply (h z old nr).move (t := t) (a z old nr) old _ _ (fun _ _ _ _ => Iff.rfl)
  · change (if z ∈ s.batch c f then _ else _) = _
    rw [ite_eq_right mem]
  · intro u v lu lv le
    have bound := q.tracked.table.budget
    have lim := p.tracked.table.budget
    rw [rank_le (bound _ (stable u lu).2.2).le (bound _ (stable v lv).2.2).le,
      (stable u lu).1,(stable v lv).1,(stable u lu).2.1,(stable v lv).2.1]
    exact (rank_le (lim _ lu).le (lim _ lv).le).mp le

variable [DecidableEq F]

theorem ArmSeals.insert (h : c.ArmSeals s) (a : c.ArmParts s) (p : Forest s) (o : Origins s)
    (loc : c.Local s) (sp : c.Space s) (r : c.Route s x y f)
    (m : c.NewArm s f g) (q : Forest (c.insertArm s k x y f (c.step s f g))) :
    c.ArmSeals (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let w := s.pivot d
  let t := c.insertArm s k x y f d
  have ext : c.Extension s t d := m.splice.extend
  intro z l nr
  have prev : s.retired z = false ∧ z ≠ d.g := by simpa [insertArm,State.join,State.install,
    State.pivot,d] using nr
  by_cases mem : z ∈ w.batch c f
  · apply ArmSeal.fresh (retiring := some (d.g,d.bud)) q l
    · intro a b e
      cases e
      exact prev.2
    · change (if z ∈ w.batch c f then _ else _) = _
      rw [ite_eq_left mem]
      rfl
  have eq : t.frag z = if z = d.tip then [z] else s.frag z := by
    change (if z ∈ w.batch c f then _ else _) = _
    rw [ite_eq_right mem]
    rfl
  by_cases tip : z = d.tip
  · exact ArmSeal.single (eq.trans (ite_eq_left tip))
  have old : s.labeled z = true := by
    change (w.labeled z || (w.batch c f).contains z) = true at l
    have wl : w.labeled z = true := by simpa [mem] using l
    simpa [w,State.pivot,tip] using wl
  exact (h z old prev.1).pivot (a z old prev.1) old p o ext (m.valid loc.toCore sp)
    (m.register (k := k) loc sp r).whole rfl (eq.trans (ite_eq_right tip))

theorem ArmSeals.plain (h : c.ArmSeals s) (a : c.ArmParts s) (loc : c.Local s)
    (line : c.Virgin s y) (lab : s.labeled u = true)
    : c.ArmSeals (c.discover s k u y false) := by
  let t := c.discover s k u y false
  intro x l nr
  by_cases fresh : x = c.mate y
  · apply ArmSeal.single
    simp [discover,lower,fresh]
  have old : s.labeled x = true := by simpa [discover,lower,prepare,fresh] using l
  apply (h x old nr).move (t := t) (a x old nr) old _ (line.plain loc.budget lab).keep
    (fun _ _ _ _ => Iff.rfl)
  simp [t,discover,lower,prepare,fresh]

omit [Fintype V] [DecidableEq F] in
theorem sole_immediate (v : d.Valid c.base s.A) (made : d = c.make s u y (c.pair y))
    (same : c.base (c.mate y) = c.base y) (z : V) : Adj (d.after s.A) y z ↔ z = d.tip := by
  have g : d.g = y := by rw [made]; rfl
  constructor
  · intro e
    have edge : Adj (d.after s.A) d.g z := g.symm ▸ e
    have inside : d.inside z = true := Bool.eq_true_of_not_eq_false fun miss =>
      v.retired miss edge
    have miss : z ≠ d.bud := fun eq => v.preserved.flip edge (by rw [eq,v.sideB,v.sideG])
    rw [made] at inside miss ⊢
    simp only [make,pair,Bool.or_eq_true,beq_iff_eq] at inside
    rcases inside with ((rfl|rfl)|b)|t
    · exact (v.preserved.flip e rfl).elim
    · exact (v.preserved.flip e (by exact same.symm)).elim
    · exact (miss b).elim
    · exact t
  · rintro rfl
    rw [← g]
    exact v.links.2.2.symm

theorem ArmSeals.instant (h : c.ArmSeals s) (a : c.ArmParts s) (loc : c.Local s) (sp : c.Space s)
    (p : Forest s) (o : Origins s) (same : c.base (c.mate y) = c.base y)
    (line : c.Virgin s y) (lab : s.labeled u = true)
    (ry : c.real y = true) (rm : c.real (c.mate y) = true)
    (edge : Adj s.A u y) (both : Adj s.A u (c.mate y))
    (q : Forest (c.discover s k u y true)) : c.ArmSeals (c.discover s k u y true) := by
  let d := c.make s u y (c.pair y)
  let t := c.instant s k u y d
  have data : c.PivotData s t k d := immediate_data loc sp line rfl lab edge both
  have ext := data.extension
  intro x l nr
  have prev : s.retired x = false ∧ x ≠ y := by
    simpa [discover,Config.instant,State.join,lower,State.pivot,prepare,make] using nr
  change t.labeled x = true at l
  change c.ArmSeal t x
  by_cases fresh : x = c.mate y
  · subst x
    have pm : t.path (c.mate y) = (s.path u ++ [d.bud,d.tip]) ++ [y,c.mate y] := by
      simp [t,Config.instant,State.join,lower]
    have ft : t.frag (c.mate y) = [d.tip,y,c.mate y] := by
      simp [t,Config.instant,State.join,lower]
    have levels := (loc.mass _ lab).immediate ext.bud ext.tip ry rm
    have lt : c.height t d.tip < c.height t (c.mate y) := by
      rw [ext.level _ (.inr rfl),ext.toSplice.level_tip]
      change c.height s u < Path.level c.real (t.path (c.mate y))
      rw [pm,levels.1.level]
      exact Nat.lt_succ_self _
    intro v m later
    simp [ft] at m
    rcases m with rfl|rfl|rfl
    · have labTip : t.labeled d.tip = true := by
        simp [t,Config.instant,State.join,lower,State.pivot]
      exact (not_le_of_gt later (rank_lower q.tracked.table.budget labTip l lt)).elim
    · exact ⟨d.tip,ft,sole_immediate data.valid rfl same⟩
    · exact (lt_irrefl _ later).elim
  by_cases tip : x = d.tip
  · apply ArmSeal.single
    simp only [t,Config.instant,State.join,lower,State.pivot,ite_eq_right fresh,
      ite_eq_right prev.2,ite_eq_left tip]
  have old : s.labeled x = true := by
    simpa [t,Config.instant,State.join,lower,State.pivot,prepare,prev.2,fresh,tip] using l
  have eq : t.frag x = s.frag x := by
    simp [t,Config.instant,State.join,lower,State.pivot,prepare,prev.2,fresh,tip]
  exact (h x old prev.1).pivot (a x old prev.1) old p o ext data.valid
    data.register.whole data.matrix eq

theorem ArmSeals.step (h : c.ArmSeals s) (a : c.ArmParts s) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (step : c.model.Mutation c.ChartSource s k t) : c.ArmSeals t := by
  have pre := bank.beforeChart (F := F)
  have good := step.ready.good
  obtain ⟨p,o⟩ := good.2.2
  have loc := pre.table s ⟨good,p.tracked.table⟩
  have sp := pre.space s good
  have q := pre.forest ne step p
  cases step with
  | @grow i j u v scan _ _ slot inp un hit =>
    obtain ⟨line,_,same,ry,rm⟩ := loc.virgin inp un
    have lab := (loc.ord.slots _ _ _ slot).1
    change Forest (c.discover s k u v (c.model.edge s u (c.mate v))) at q
    change c.ArmSeals (c.discover s k u v (c.model.edge s u (c.mate v)))
    cases flag : c.model.edge s u (c.mate v) with
    | false =>
      rw [flag] at q
      exact h.plain a loc line lab
    | true =>
      rw [flag] at q
      exact h.instant a loc sp p o same line lab ry rm (edge_iff.mp hit) (edge_iff.mp flag) q
  | @blossom j i b x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    change Forest (c.merge s k x y) at q
    change c.ArmSeals (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found] at q ⊢
      exact h.insert a p o loc sp r m q
    · rw [reuse_eq eq found] at q ⊢
      exact h.reuse a p q

theorem ArmSeals.trace (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    {A : V → V → F} {m : ℕ} (tr : c.Changes c.ChartSource (c.start A) m s) :
    c.ArmSeals s := by
  induction tr with
  | refl =>
    intro x l _
    apply ArmSeal.single
    simp [Config.start] at l ⊢
    exact l
  | next tr step ih => exact ih.step (ArmParts.trace bank ne tr) bank ne step

end UMP.HI.Config
