import UMP.HIMergeCutClock

/-! # Reading Step 4 in order of decreasing ranks of the redirected parents -/
namespace UMP.HI.Config
open Reverse
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {s t w : State V F} {x y z u v a g : V} {c : Config V} {k m h i j : ℕ}
    {A : V → V → F} {f : Fork V}


omit [Field F] [Fintype V] [DecidableEq F] in
theorem batch_order (mz : z ∈ w.batch c f) (ma : a ∈ w.batch c f)
    (before : (w.batch c f).idxOf z < (w.batch c f).idxOf a) (live : w.retired z = false) :
    c.rank w (w.parent a) < c.rank w (w.parent z) ∨
      (c.rank w (w.parent a) = c.rank w (w.parent z) ∧ w.retired a = false) := by
  let le := fun x y =>
    let i := c.rank w (w.parent x)
    let j := c.rank w (w.parent y)
    decide (j < i) || (i == j && (w.retired x || !w.retired y))
  have trans : ∀ x y z, le x y = true → le y z = true → le x z = true := by
    intro x y z
    cases hx : w.retired x <;> cases hy : w.retired y <;> cases hz : w.retired z <;>
      simp [le,hx,hy,hz] <;> omega
  have total : ∀ x y, (le x y || le y x) = true := by
    intro x y
    cases hx : w.retired x <;> cases hy : w.retired y <;> simp [le,hx,hy] <;> omega
  have ordered : (w.batch c f).Pairwise (fun x y => le x y = true) :=
    List.pairwise_mergeSort trans total _
  have e := List.pairwise_iff_getElem.mp ordered _ _
    (List.idxOf_lt_length_of_mem mz) (List.idxOf_lt_length_of_mem ma) before
  rw [List.getElem_idxOf,List.getElem_idxOf] at e
  simp [le,live] at e
  exact e.imp_right fun p => ⟨p.1.symm,p.2⟩

/-- The state before installing the sorted batch. The rank comparison
uses this state's radix, not the old radix and not the enlarged one. -/
structure CutLayout (c : Config V) (s t w : State V F) (x y : V) (f : Fork V) (k : ℕ) : Prop where
  found : s.fork x y = some f
  route : c.Route s x y f
  bound : Bounded w
  has : ∀ z, s.labeled z = true → w.labeled z = true
  old : ∀ z, Pending s z → w.labeled z = false
  parent : ∀ z ∈ w.batch c f, w.labeled (w.parent z) = true
  equal : ∀ z ∈ w.batch c f, ∀ a ∈ w.batch c f,
    w.parent z = w.parent a → s.parent z = s.parent a
  strict : ∀ z ∈ w.batch c f,
    suffix (w.path (chosen f x y z)) z = suffix (s.path (chosen f x y z)) z
  block : ∀ z ∈ w.batch c f, t.labeled (t.block z) = false
  install : ∃ ret mask b d, t = (w.install c (w.batch c f) (w.armsPath f x y) ret).join k mask b d ∧
    ∀ g b, ret = some (g,b) → w.retired g = true

theorem MergeScan.layout (hs : c.MergeScan s k x y) (bank : c.Bank) :
    ∃ f w, c.CutLayout s (c.merge s k x y) w x y f k := by
  obtain ⟨b,i,j,scan,kh,hh,hi,hj,high,low,edge,sep,same⟩ := hs
  have pre := bank.beforeChart (F := F)
  have p := scan.good.2.2.1
  have loc := pre.table _ ⟨scan.good,p.tracked.table⟩
  have sp := pre.space _ scan.good
  have lx := (loc.ord.slots _ _ _ high).1
  have ly := (loc.ord.slots _ _ _ low).1
  obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
  by_cases eq : f.left = f.right
  · obtain ⟨g,m⟩ := branch eq
    rw [m.merge found]
    let d := c.step s f g
    let w := s.pivot d
    let t := c.insertArm s k x y f d
    have reg : s.Register t k d.inside d.bud := m.register loc sp r
    have has (z) (l : s.labeled z = true) : w.labeled z = true := by simp [w,State.pivot,l]
    have tip : w.labeled d.tip = true := by simp [w,State.pivot]
    have par (z) (mz : z ∈ w.batch c f) :
        s.labeled (s.parent z) = true ∧
          (w.parent z = s.parent z ∨ w.parent z = d.tip ∧ s.parent z = d.c) := by
      have old := r.known _ (f.contains s (State.batch_mem.mp mz).1)
      have oz : d.old z := sp.old (.inr old)
      refine ⟨loc.ord.pred _ old,?_⟩
      change s.redirect d z = _ ∨ s.redirect d z = _ ∧ _
      rw [State.redirect,ite_eq_right (not_or.mpr ⟨oz.1,oz.2⟩)]
      split
      · next h => exact .inr ⟨rfl,h.2⟩
      exact .inl rfl
    refine ⟨f,w,found,r,?_,has,?_,?_,?_,?_,?_,
      ⟨some (d.g,d.bud),d.inside,d.bud,d.tip,rfl,?_⟩⟩
    · intro z lz
      have anc := loc.budget _ m.splice.anchor
      change (s.labeled z || z == d.tip) = true at lz
      change s.shift d z < s.bound + 1
      by_cases e : z = d.tip
      · simp only [State.shift,e,ite_true]
        exact Nat.succ_lt_succ anc
      have l : s.labeled z = true := by simpa [e] using lz
      have := loc.budget _ l
      rw [State.shift,ite_eq_right e]; split <;> omega
    · intro z hz
      have oz : d.old z := sp.old (.inr hz.1)
      simp [w,State.pivot,hz.2,oz.2]
    · intro z mz
      obtain ⟨l,h⟩ := par _ mz
      rcases h with e|⟨e,_⟩
      · rw [e]; exact has _ l
      · rw [e]; exact tip
    · intro z mz a ma same
      obtain ⟨lz,hz⟩ := par _ mz
      obtain ⟨la,ha⟩ := par _ ma
      rcases hz with ez|⟨ez,bz⟩ <;> rcases ha with ea|⟨ea,ba⟩ <;> rw [ez,ea] at same
      · exact same
      · exact ((m.splice.fresh _ lz).2 same).elim
      · exact ((m.splice.fresh _ la).2 same.symm).elim
      · exact bz.trans ba.symm
    · intro z mz
      obtain ⟨arm,fr⟩ := State.batch_mem.mp mz
      have n : arrivals s f z := ⟨arm,(Bool.or_eq_false_iff.mp fr).1⟩
      exact m.tail sp r n (by unfold chosen; split <;> assumption)
    · intro z mz
      change t.labeled (t.block z) = false
      rw [reg.rewrite (m.inside (f.contains s (State.batch_mem.mp mz).1))]
      exact reg.bud.2
    · rintro _ _ e
      cases e
      simp [w,State.pivot]
  · rw [reuse_eq eq found]
    have tr := p.tracked
    have ent := p.walks.entry p.simple tr.dormant tr.names found
    have reg := (tr.names.inherit_of_entry tr.exits tr.dormant p.simple found eq r.known ent).register c k x y
    refine ⟨f,s,found,r,loc.budget,fun _ h => h,fun _ h => h.2,?_,fun _ _ _ _ e => e,
      fun _ _ => rfl,?_,⟨none,f.inside s,s.bud f.left,s.tip f.left,rfl,by simp⟩⟩
    · exact fun _ mz => loc.ord.pred _ (r.known _ (f.contains s (State.batch_mem.mp mz).1))
    · intro z mz
      rw [reg.rewrite (f.contains s (State.batch_mem.mp mz).1)]
      exact reg.bud.2

omit [DecidableEq F] in
theorem CutLayout.new (d : c.CutLayout s t w x y f k)
    (l : t.labeled z = true) (u : w.labeled z = false) :
    z ∈ w.batch c f ∧ t.path z = w.armsPath f x y z ∧
    t.pos z = w.bound + (w.batch c f).idxOf z := by
  obtain ⟨ret,mask,b,d',rfl,_⟩ := d.install
  have mem : z ∈ w.batch c f := by
    change (w.labeled z || (w.batch c f).contains z) = true at l
    simpa [u] using l
  obtain ⟨eq,_,pos⟩ := State.install_new (c := c) (paths := w.armsPath f x y) (ret := ret) mem
  exact ⟨mem,eq,pos⟩

omit [DecidableEq F] in
theorem CutLayout.prev (d : c.CutLayout s t w x y f k)
    (l : w.labeled z = true) :
    t.path z = w.path z ∧ t.pos z = w.pos z := by
  obtain ⟨ret,mask,b,d',rfl,_⟩ := d.install
  exact State.install_old (c := c) (paths := w.armsPath f x y) (ret := ret)
    (State.old_batch (c := c) (f := f) l)

omit [DecidableEq F] in
theorem CutLayout.arrival (d : c.CutLayout s t w x y f k) (mz : z ∈ w.batch c f) :
    arrivals s f z :=
  ⟨(State.batch_mem.mp mz).1,Bool.eq_false_iff.mpr fun l =>
    State.old_batch (d.has _ l) mz⟩

omit [DecidableEq F] in
theorem CutLayout.back (d : c.CutLayout s t w x y f k)
    (lz : w.labeled z = true) (la : w.labeled a = true)
    (bound : Bounded t) (tz : t.labeled z = true) (ta : t.labeled a = true) :
    c.rank t z ≤ c.rank t a ↔ c.rank w z ≤ c.rank w a := by
  rw [rank_le (d.bound _ lz).le (d.bound _ la).le,rank_le (bound _ tz).le (bound _ ta).le,
    (d.prev lz).2,(d.prev la).2,height,height,(d.prev lz).1,(d.prev la).1]
  rfl

omit [DecidableEq F] in
theorem CutLayout.retired (d : c.CutLayout s t w x y f k) : t.retired = w.retired := by
  obtain ⟨_,_,_,_,rfl,_⟩ := d.install
  rfl

omit [DecidableEq F] in
theorem CutLayout.parents (d : c.CutLayout s t w x y f k) : t.parent = w.parent := by
  obtain ⟨_,_,_,_,rfl,_⟩ := d.install
  rfl

omit [DecidableEq F] in
theorem CutLayout.pos (d : c.CutLayout s t w x y f k)
    (l : w.labeled a = true) (pend : Pending s z) (lz : t.labeled z = true) :
    t.pos a < t.pos z := by
  rw [(d.prev l).2,(d.new lz (d.old _ pend)).2.2]
  exact (d.bound _ l).trans_le (Nat.le_add_right _ _)

/-- Strictly later in the post-merge order implies strictly earlier parent.
The equality case of the sorting key really uses retirement. -/
theorem CutLayout.invert (d : c.CutLayout s (c.merge s k x y) w x y f k)
    (h : c.MergeScan s k x y) (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (init : c.StageData (c.start A)) (tr : c.Changes c.ChartSource (c.start A) m s)
    (ok : c.ChartSource (c.merge s k x y)) (pend : Pending s z)
    (lz : (c.merge s k x y).labeled z = true) (live : (c.merge s k x y).retired z = false)
    (ka : (c.merge s k x y).known a = true) (la : (c.merge s k x y).labeled a = true)
    (lt : c.rank (c.merge s k x y) z < c.rank (c.merge s k x y) a) :
    let t := c.merge s k x y
    c.rank t (t.parent a) < c.rank t (t.parent z) := by
  intro t
  have core := bank.beforeChart.core _ ok
  have kz := (ArmStep.mutation bank ne h.step).known _ pend.1
  have lpz : t.labeled (t.parent z) = true := core.ord.pred _ kz
  have lpa : t.labeled (t.parent a) = true := core.ord.pred _ ka
  have budget : Bounded t := ok.2.2.1.tracked.table.budget
  obtain ⟨before,age,post⟩ := ParentClock.before bank init tr h.step
  obtain ⟨clock,fresh⟩ := h.clock bank before age post
  have cz : c.height t z + c.height t (t.parent z) = 2*k+1 := fresh _ pend lz
  have ca : c.height t a + c.height t (t.parent a) ≤ 2*k+1 := clock _ ka la
  by_contra! le
  have low : c.height t (t.parent z) ≤ c.height t (t.parent a) := budget.monotone lpz lpa le
  have pos : t.pos z < t.pos a := by
    by_contra! rev
    exact lt.not_ge ((rank_le (budget _ la).le (budget _ lz).le).mpr (by omega))
  have off : w.labeled a = false := Bool.eq_false_iff.mpr fun l => pos.asymm (d.pos l pend lz)
  obtain ⟨mz,_,pz⟩ := d.new lz (d.old _ pend)
  obtain ⟨ma,_,pa⟩ := d.new la off
  have ordered : (w.batch c f).idxOf z < (w.batch c f).idxOf a :=
    Nat.lt_of_add_lt_add_left (pz.symm.trans_lt (pos.trans_eq pa))
  have same : w.parent z = w.parent a := by
    have p : t.parent = w.parent := d.parents
    rw [p] at lpz lpa le
    have back := (d.back (d.parent _ mz) (d.parent _ ma) budget lpz lpa).mp le
    have r := batch_order mz ma ordered (by rw [← d.retired]; exact live)
    have eq := (r.resolve_left back.not_gt).1
    exact core.ord.unique _ _ lpz lpa (le_antisymm le
      ((d.back (d.parent _ ma) (d.parent _ mz) budget lpa lpz).mpr eq.le))
  have retired := h.tie_retired bank d.found (d.arrival mz) (d.arrival ma)
    (d.equal _ mz _ ma same) (fun e => pos.ne (congrArg t.pos e))
  rw [d.retired] at retired live
  have after := (batch_order mz ma ordered live).resolve_left (by rw [same]; exact lt_irrefl _)
  simp [live,after.2] at retired

end UMP.HI.Config
