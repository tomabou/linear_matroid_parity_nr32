import UMP.HIStageInsert

/-! # First-neighbor order for both discovery callbacks -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

theorem ParentStage.plain (age : c.ParentStage s k) (loc : c.Local s) (p : c.Virgin s y)
    (first : c.FirstLine s u y) (lab : s.labeled u = true) (lev : c.height s u = k)
    (ry : c.real y = true) (rm : c.real (c.mate y) = true)
    (tab : Maintained (c.discover s k u y false)) (places : c.Locations (c.discover s k u y false)) :
    let t := c.discover s k u y false
    c.ParentStage t k ∧ c.FirstOrder t := by
  let t := c.discover s k u y false
  have keep : c.KeepsRanks s t := (p.plain (k := k) loc.budget lab).keep
  have stable (z) (l : s.labeled z = true) : c.height t z = c.height s z := by
    simp [t,discover,height,lower,prepare,(p.away (.inl l)).2]
  have bound : c.ParentStage t k := by
    intro z hz
    cases e : c.pair y z with
    | true =>
      rw [show t.parent z = u by simp [t,discover,lower,prepare,e],stable _ lab,lev]
    | false =>
      have old : s.known z = true := by simpa [t,discover,lower,prepare,e] using hz
      rw [show t.parent z = s.parent z by simp [t,discover,lower,prepare,e]]
      exact (stable _ (loc.ord.pred _ old)).trans_le (age _ old)
  refine ⟨bound,?_⟩
  intro x z hx l e
  change t.known x = true at hx
  change t.labeled z = true at l
  change c.rank t (t.parent x) ≤ c.rank t z
  cases seen : s.labeled z with
  | true =>
    cases ex : c.pair y x with
    | true =>
      rw [show t.parent x = u by simp [t,discover,lower,prepare,ex]]
      exact keep _ _ lab seen (first x z (pair_iff.mp ex) seen e)
    | false =>
      have old : s.known x = true := by simpa [t,discover,lower,prepare,ex] using hx
      rw [show t.parent x = s.parent x by simp [t,discover,lower,prepare,ex]]
      exact keep _ _ (loc.ord.pred _ old) seen (loc.ord.so1 _ _ old seen e)
  | false =>
    have eq : z = c.mate y := by simpa [t,discover,lower,prepare,seen] using l
    have path : t.path z = s.path u ++ [y,c.mate y] := by simp [t,discover,lower,eq]
    apply rank_lower tab.budget (places.parent _ hx) l
    apply (bound _ hx).trans_lt
    change k < Path.level c.real (t.path z)
    rw [path,((loc.mass _ lab).lower ry rm).level,lev]
    exact Nat.lt_succ_self _

theorem ParentStage.instant (age : c.ParentStage s k) (loc : c.Local s) (sp : c.Space s)
    (p : c.Virgin s y) (first : c.FirstLine s u y) (lab : s.labeled u = true)
    (lev : c.height s u = k) (ry : c.real y = true) (rm : c.real (c.mate y) = true)
    (edge : Adj s.A u y) (both : Adj s.A u (c.mate y))
    (tab : Maintained (c.discover s k u y true)) (places : c.Locations (c.discover s k u y true)) :
    let t := c.discover s k u y true
    c.ParentStage t k ∧ c.FirstOrder t := by
  let d := c.make s u y (c.pair y)
  let t := c.instant s k u y d
  have data : c.PivotData s t k d := immediate_data loc sp p rfl lab edge both
  have exn := data.extension
  have oldLine (z) (hz : (c.model (F := F)).line y z) : d.old z := by
    rcases hz with rfl|eq
    · exact data.valid.old_of_adj edge.symm
    · rw [eq]; exact data.valid.old_of_adj both.symm
  have op := p.immediate (k := k) exn.toSplice (fun _ hz => sp.old (.inr hz)) oldLine
    (fun _ oz => by rw [make_old oz]; exact pair_iff) data.valid.t
  have root : c.height t d.c = k := (exn.prior lab).trans lev
  have tip : c.height t d.tip = k := (exn.level _ (.inr rfl)).trans (exn.toSplice.level_tip.trans lev)
  have bound : c.ParentStage t k := by
    intro z hz
    rcases op.known z hz with ⟨_,old|new⟩|b|v
    · rw [show t.parent z = s.parent z from op.parent _ old]
      exact (exn.prior (loc.ord.pred _ old)).trans_le (age _ old)
    · rw [show t.parent z = d.tip from op.redirect _ new,tip]
    · rw [b,data.first,root]
    · rw [v,show t.parent d.tip = d.c from op.tp,root]
  have late : c.Later s t k d.tip := by
    intro z l miss ne
    have pair : z = c.mate y ∨ z = y := by
      simpa [t,Config.instant,State.join,lower,State.pivot,prepare,miss,ne] using l
    have pre : Path.At c.real (s.path u) k := lev ▸ loc.mass _ lab
    have paths := pre.immediate (sp.dummy (!c.base u)) (sp.dummy (c.base u)) ry rm
    change k < Path.level c.real (t.path z)
    simp only [t,Config.instant,State.join,lower,d,make]
    split
    · rw [paths.1.level]; exact Nat.lt_succ_self _
    · next nm =>
      rw [ite_eq_left (And.intro (pair.resolve_left nm)
        (show (some (c.reserve s.used (c.base u))).isSome = true from rfl)),paths.2.level]
      exact Nat.lt_succ_self _
  exact ⟨bound,fun _ _ hx hy e => op.so1 data.valid loc.ord first (bound.latest late tab places) hx hy e⟩

end UMP.HI.Config
