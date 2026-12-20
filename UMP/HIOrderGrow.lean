import UMP.HIOrderInsert

/-! # Block order on discovery of an original pair -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k : ℕ} {u y : V} {P : State V F → Prop}

theorem BlockOrder.plain (a : c.BlockOrder s) (loc : c.Local s) (p : c.Virgin s y)
    (lab : s.labeled u = true) (ry : c.real y = true) (rm : c.real (c.mate y) = true)
    (tab : Maintained (c.discover s k u y false)) (orig : Origins (c.discover s k u y false)) :
    c.BlockOrder (c.discover s k u y false) := by
  let t := c.discover s k u y false
  have out (z : V) (h : c.pair y z = false) : c.pair y (s.block z) = false :=
    (loc.pair_whole p _ _ (a.fixed z)).trans h
  have yy : c.pair y y = true := pair_names.mpr (.inl rfl)
  apply blockOrder_of_known tab orig
  · intro z
    change (c.prepare s u y).block ((c.prepare s u y).block z) = (c.prepare s u y).block z
    cases e : c.pair y z with
    | true => simp [prepare,e,yy]
    | false => simp [prepare,e,out z e,a.fixed]
  intro z hz
  cases e : c.pair y z with
  | false =>
    have ne := ne_of_apply_ne (c.pair y) (show c.pair y z ≠ c.pair y (c.mate y) by
      rw [e,pair_names.mpr (.inr rfl)]; decide)
    have old : s.known z = true := by simpa [discover,lower,prepare,e] using hz
    have keep : c.KeepsRanks s t := (p.plain (k := k) loc.budget lab).keep
    apply a.off loc keep old
    · simp [t,discover,lower,prepare,e]
    · simp [t,discover,lower,prepare,e]
    · simp [t,discover,lower,prepare,out z e]
    · simp [t,discover,lower,prepare,ne]
  | true =>
    have par : t.parent z = u := by simp [t,discover,lower,prepare,e]
    have root : t.parent (t.block z) = u := by simp [t,discover,lower,prepare,e,yy]
    change c.FloorOK t z
    rw [FloorOK,floorRank,root,par]
    refine ⟨le_rfl,fun l => ?_⟩
    have off := (p.fresh z (pair_iff.mp e)).2
    have mz : z = c.mate y := by simpa [t,discover,lower,prepare,off] using l
    have lu : t.labeled u = true := by simp [t,discover,lower,prepare,lab]
    apply rank_lower tab.budget lu l
    have stable : c.height t u = c.height s u := by
      simp [height,t,discover,lower,prepare,(p.away (.inl lab)).2]
    have fresh : t.path z = s.path u ++ [y,c.mate y] := by simp [t,discover,lower,mz]
    rw [stable]
    change c.height s u < Path.level c.real (t.path z)
    rw [fresh,((loc.mass _ lab).lower ry rm).level]
    exact Nat.lt_succ_self _

theorem BlockOrder.instant (a : c.BlockOrder s) (loc : c.Local s) (sp : c.Space s)
    (p : c.Virgin s y) (lab : s.labeled u = true) (ry : c.real y = true)
    (rm : c.real (c.mate y) = true) (edge : Adj s.A u y) (both : Adj s.A u (c.mate y))
    (tab : Maintained (c.discover s k u y true)) (orig : Origins (c.discover s k u y true)) :
    c.BlockOrder (c.discover s k u y true) := by
  let d := c.make s u y (c.pair y)
  let t := c.instant s k u y d
  have data : c.PivotData s t k d := immediate_data loc sp p rfl lab edge both
  apply a.register loc tab orig data.register data.extension.keep data.external
  intro z ins _
  change c.FloorOK t z
  rw [FloorOK,floorRank,data.register.rewrite ins,data.first]
  by_cases b : z = d.bud
  · subst z
    rw [data.first]
    exact ⟨le_rfl,fun l => Bool.noConfusion (data.register.bud.2.symm.trans l)⟩
  by_cases v : z = d.tip
  · subst z
    have par : t.parent d.tip = d.c := by simp [t,Config.instant,State.join,lower,State.pivot,State.redirect]
    rw [par]
    exact ⟨le_rfl,fun _ => data.extension.after⟩
  have oz : d.old z := ⟨b,v⟩
  have pair := (make_old oz).symm.trans ins
  have par : t.parent z = d.tip := by
    change (c.prepare s u y).redirect d z = d.tip
    rw [State.redirect,ite_eq_right (not_or.mpr ⟨b,v⟩)]
    exact ite_eq_left ⟨ins,by simp [prepare,pair]; rfl⟩
  rw [par]
  refine ⟨data.extension.after,fun l => ?_⟩
  apply rank_lower tab.budget (data.register.keep _ lab) l
  have paths := (loc.mass _ lab).immediate (sp.dummy (!c.base u)) (sp.dummy (c.base u)) ry rm
  change c.height t u < Path.level c.real (t.path z)
  rw [data.extension.prior lab]
  simp only [t,Config.instant,State.join,lower,d,make]
  split
  · rw [paths.1.level]; exact Nat.lt_succ_self _
  · next neq =>
    have eq := (pair_names.mp pair).resolve_right neq
    rw [ite_eq_left (And.intro eq (show (some (c.reserve s.used (c.base u))).isSome = true from rfl)),paths.2.level]
    exact Nat.lt_succ_self _

theorem BeforeStep.blockOrder (pre : c.BeforeStep P) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (step : c.model.Mutation P s k t) (p : Forest s) (old : Origins s) (a : c.BlockOrder s) :
    c.BlockOrder t := by
  have loc := pre.table s ⟨step.ready.good,p.tracked.table⟩
  have sp := pre.space _ step.ready.good
  have tab := pre.maintain step p.tracked.table
  have orig := pre.origins ne step p old
  cases step with
  | @grow i j u y scan _ _ slot inp un edge =>
    obtain ⟨line,_,_,ry,rm⟩ := loc.virgin inp un
    have lab := (loc.ord.slots _ _ _ slot).1
    cases flag : c.model.edge s u ((c.model (F := F)).mate y) with
    | false =>
      rw [flag] at tab orig
      exact a.plain (k := k) loc line lab ry rm tab orig
    | true =>
      rw [flag] at tab orig
      exact a.instant (k := k) loc sp line lab ry rm (edge_iff.mp edge) (edge_iff.mp flag) tab orig
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    change Maintained (c.merge s k x y) at tab
    change Origins (c.merge s k x y) at orig
    change c.BlockOrder (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found] at tab orig ⊢
      exact a.insert loc sp p old r found m kh hh high low edge tab orig
    · rw [reuse_eq eq found] at tab orig ⊢
      exact a.reuse loc p old r found eq kh hh high low edge tab orig

end UMP.HI.Config
