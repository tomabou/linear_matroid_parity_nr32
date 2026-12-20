import UMP.HIMergeRank

/-! # The current height sum of a labeled vertex and its current parent -/
namespace UMP.HI.Config
open Reverse
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {s t w : State V F} {x y z u v a g : V} {c : Config V} {k m h i j : ℕ}
    {A : V → V → F} {f : Fork V}


def ParentClock (c : Config V) (s : State V F) (k : ℕ) :=
  ∀ z, s.known z = true → s.labeled z = true →
    c.height s z + c.height s (s.parent z) ≤ 2*k+1

theorem ParentClock.grow (before : c.ParentClock s k) (loc : c.Local s) (sp : c.Space s)
    (slot : c.model.vl s k i = some u) (inp : (c.model (F := F)).input j = some y)
    (un : c.model.unseen s y = true) (e : c.model.edge s u y = true)
    (post : c.ParentStage (c.discover s k u y (c.model.edge s u (c.mate y))) k) :
    c.ParentClock (c.discover s k u y (c.model.edge s u (c.mate y))) k := by
  obtain ⟨p,_,_,ry,rz⟩ := loc.virgin inp un
  obtain ⟨lab,lev⟩ := loc.ord.slots k i u slot
  have pre : Path.At c.real (s.path u) k := lev ▸ loc.mass u lab
  cases flag : c.model.edge s u (c.mate y) <;> rw [flag] at post
  · let t := c.discover s k u y false
    have stable (z) (l : s.labeled z = true) : c.height t z = c.height s z := by
      simp [t,discover,height,lower,prepare,(p.away (.inl l)).2]
    intro z kz lz
    change c.height t z + c.height t (t.parent z) ≤ _
    cases l : s.labeled z with
    | true =>
      obtain ⟨a,b⟩ := p.away (.inl l)
      have old : s.known z = true := by simpa [discover,lower,prepare,pair,a,b] using kz
      rw [stable _ l,show t.parent z = s.parent z by simp [t,discover,lower,prepare,pair,a,b],
        stable _ (show s.labeled (s.parent z) = true from loc.ord.pred _ old)]
      exact before _ old l
    | false =>
      have eq : z = c.mate y := by simpa [discover,lower,prepare,l] using lz
      have ht : c.height t z = k+1 := by
        simpa [height,t,discover,lower,eq] using (pre.lower ry rz).level
      rw [ht]; exact (Nat.add_le_add_left (post _ kz) _).trans (by omega)
  · let d := c.make s u y (c.pair y)
    let t := c.instant s k u y d
    have exn := (immediate_data (k := k) (d := d) loc sp p rfl lab
      (edge_iff.mp e) (edge_iff.mp flag)).extension
    intro z kz lz
    change t.known z = true at kz
    change t.labeled z = true at lz
    change c.height t z + c.height t (t.parent z) ≤ _
    cases l : s.labeled z with
    | true =>
      obtain ⟨a,b⟩ := p.away (.inl l)
      have oz : d.old z := sp.old (.inl l)
      have old : s.known z = true := by
        simpa [t,instant,State.join,lower,State.pivot,prepare,pair,a,b,oz.1,oz.2] using kz
      have par : t.parent z = s.parent z := by
        change (c.prepare s u y).redirect d z = _
        have out : d.inside z = c.pair y z := make_old oz
        simp [State.redirect,oz.1,oz.2,out,prepare,pair,a,b]
      rw [exn.prior l,par,exn.prior (show s.labeled (s.parent z) = true from loc.ord.pred _ old)]
      exact before _ old l
    | false =>
      have ht : c.height t z ≤ k+1 := by
        by_cases eq : z = d.tip
        · rw [eq,exn.level _ (.inr rfl),exn.toSplice.level_tip]
          exact le_trans lev.le (Nat.le_succ _)
        have pair : z = c.mate y ∨ z = y := by
          simpa [t,instant,State.join,lower,State.pivot,prepare,l,eq] using lz
        have paths := pre.immediate (sp.dummy (!c.base u)) (sp.dummy (c.base u)) ry rz
        simp only [height,t,instant,State.join,lower]
        split
        · exact paths.1.level.le
        · next nm =>
          rw [ite_eq_left (And.intro (pair.resolve_left nm)
            (show (some d.tip).isSome = true from rfl))]
          exact paths.2.level.le
      exact (Nat.add_le_add ht (post _ kz)).trans (by omega)

theorem MergeScan.clock (hs : c.MergeScan s k x y) (bank : c.Bank)
    (before : c.ParentClock s k) (age : c.ParentStage s k)
    (post : c.ParentStage (c.merge s k x y) k) :
    let t := c.merge s k x y
    c.ParentClock t k ∧ ∀ z, Pending s z → t.labeled z = true →
      c.height t z + c.height t (t.parent z) = 2*k+1 := by
  obtain ⟨b,i,j,scan,kh,hh,hi,hj,high,low,edge,sep,same⟩ := hs
  have pre := bank.beforeChart (F := F)
  have loc := pre.table _ ⟨scan.good,scan.good.2.2.1.tracked.table⟩
  have sp := pre.space _ scan.good
  obtain ⟨lx,ex⟩ := loc.ord.slots _ _ _ high
  obtain ⟨ly,ey⟩ := loc.ord.slots _ _ _ low
  obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
  by_cases eq : f.left = f.right
  · obtain ⟨g,m⟩ := branch eq
    rw [m.merge found] at post ⊢
    let d := c.step s f g
    let w := s.pivot d
    let t := c.insertArm s k x y f d
    have ext : c.Extension s t d := m.splice.extend
    have op : Model.Step3Local d (c.tree s) (c.tree t) := m.splice.step3
    have anchor : c.height t d.c = c.height t d.tip := by
      rw [ext.prior ext.anchor,ext.level _ (.inr rfl),ext.toSplice.level_tip]
    have par (z) (old : s.known z = true) :
        c.height t (t.parent z) = c.height s (s.parent z) := by
      have e : t.parent z = if d.inside z = true ∧ s.parent z = d.c then d.tip else s.parent z :=
        op.redirect z (sp.old (.inr old)) old
      rw [e]
      split
      · next a => rw [← anchor,a.2,ext.prior ext.anchor]
      exact ext.prior (loc.ord.pred _ old)
    have fresh (z) (pend : Pending s z) (lz : t.labeled z = true) :
        c.height t z + c.height t (t.parent z) = 2*k+1 := by
      have oz : d.old z := sp.old (.inr pend.1)
      have mem : z ∈ w.batch c f := by
        change (s.labeled z || z == d.tip || (w.batch c f).contains z) = true at lz
        simpa [pend.2,oz.2] using lz
      have arr : arrivals s f z := ⟨(State.batch_mem.mp mem).1,pend.2⟩
      have lab : s.labeled (chosen f x y z) = true := by unfold chosen; split <;> assumption
      have top : Path.At c.real (w.path x) b := ex ▸ loc.pivot_mass m.splice lx
      have bot : Path.At c.real (w.path y) (2*k+1-b) := ey ▸ loc.pivot_mass m.splice ly
      have path : t.path z = w.armsPath f x y z :=
        (State.install_new (c := c) (paths := w.armsPath f x y) (ret := some (d.g,d.bud)) mem).1
      rw [par _ pend.1,height,path,armsPath_grant hh top bot (r.after m.splice m.same rfl arr oz lab)]
      have := age _ pend.1
      omega
    refine ⟨?_,fresh⟩
    intro z kz lz
    change t.labeled z = true at lz
    change c.height t z + c.height t (t.parent z) ≤ _
    rcases op.known z kz with ⟨_,old⟩|bud|tip
    · cases l : s.labeled z with
      | true =>
        rw [par _ old,ext.prior l]
        exact before _ old l
      | false => exact (fresh z ⟨old,l⟩ lz).le
    · rw [bud] at lz
      exact Bool.noConfusion ((m.register (k := k) loc sp r).bud.2.symm.trans lz)
    · have extp : t.parent z = d.c := tip.symm ▸ op.second
      have l := post _ kz
      change c.height t (t.parent z) ≤ k at l
      rw [extp,anchor,← tip] at l
      rw [extp,anchor,← tip]; omega
  · rw [reuse_eq eq found]
    let t := c.reuse s k x y f
    have stable (z) (l : s.labeled z = true) : c.height t z = c.height s z :=
      congrArg (Path.level c.real) (State.install_old (c := c) (paths := s.armsPath f x y)
        (ret := none) (State.old_batch (c := c) (f := f) l)).1
    have fresh (z) (pend : Pending s z) (lz : t.labeled z = true) :
        c.height t z + c.height t (t.parent z) = 2*k+1 := by
      have mem : z ∈ s.batch c f := by
        change (s.labeled z || (s.batch c f).contains z) = true at lz
        simpa [pend.2] using lz
      have top : Path.At c.real (s.path x) b := ex ▸ loc.mass _ lx
      have bot : Path.At c.real (s.path y) (2*k+1-b) := ey ▸ loc.mass _ ly
      have path : t.path z = s.armsPath f x y z :=
        (State.install_new (c := c) (paths := s.armsPath f x y) (ret := none) mem).1
      have par : c.height t (t.parent z) = c.height s (s.parent z) := stable _ (loc.ord.pred _ pend.1)
      rw [par,height,path,armsPath_grant hh top bot (r.before (State.batch_mem.mp mem))]
      have := age _ pend.1
      omega
    refine ⟨?_,fresh⟩
    intro z kz lz
    cases l : s.labeled z with
    | false => exact (fresh _ ⟨kz,l⟩ lz).le
    | true =>
      have par : c.height t (t.parent z) = c.height s (s.parent z) := stable _ (loc.ord.pred _ kz)
      change c.height t z + c.height t (t.parent z) ≤ _
      rw [stable _ l,par]; exact before _ kz l

theorem ParentClock.before (bank : c.Bank) (init : c.StageData (c.start A))
    (tr : c.Changes c.ChartSource (c.start A) m s) (step : c.model.Mutation c.ChartSource s k t) :
    c.ParentClock s k ∧ c.ParentStage s k ∧ c.ParentStage t k := by
  have pre := bank.beforeChart (F := F)
  have post {a b : State V F} {l : ℕ} (hd : c.StageData a)
      (mv : c.model.Mutation c.ChartSource a l b) : c.ParentStage a l ∧ c.ParentStage b l := by
    obtain ⟨o,_,j,bound,facts,age⟩ := hd
    have old : c.ParentStage a l := fun _ h => (age _ h).trans (bound.le mv)
    have ok := mv.ready.good
    exact ⟨old,(pre.first mv ok.2.2.1 ok.1.1.places o facts.active old).1⟩
  refine ⟨?_,post (init.trace bank tr) step⟩
  induction tr generalizing t k with
  | refl => exact fun _ h => by contradiction
  | @next m a l b tr mv ih =>
    have before := ih mv
    obtain ⟨old,new⟩ := post (init.trace bank tr) mv
    have source := mv.ready.good
    have loc := pre.table _ ⟨source,source.2.2.1.tracked.table⟩
    have le := (pre.stage mv).le step
    suffices c.ParentClock b l by
      intro z h e
      have := this _ h e
      omega
    cases mv with
    | grow _ _ _ slot inp un edge =>
      exact before.grow loc (pre.space _ source) slot inp un edge new
    | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
      have check : c.MergeScan a l x y :=
        ⟨h,i,j,scan,kh,hh,hi,hj,high,low,edge,sep,same⟩
      exact (check.clock bank before old new).1

end UMP.HI.Config
