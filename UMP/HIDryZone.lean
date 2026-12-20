import UMP.HIDryTrace

/-! # Reconstructing the pending-child argument on just the two contact paths -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {c : Config V} {s t : State V F} {k m : ℕ} {x y z u v : V} {f : Fork V}
    {P : State V F → Prop} {A : V → V → F}
variable {w : V}

omit [DecidableEq F] [Fintype V] [DecidableEq V] in
theorem Region.child (a : c.Region A s) (clean : CleanPath s x) (lab : s.labeled x = true)
    (mem : z ∈ s.path x) (lz : s.labeled z = true) (ne : z ≠ x) :
    c.height s z < c.height s x ∧
    (c.height s z + 1 = c.height s x → ¬ Adj A z x) ∧
    ∃ w ∈ s.path x, Pending s w ∧ s.parent w = z := by
  suffices ∀ d x, CleanPath s x → c.height s x ≤ d → s.labeled x = true → z ∈ s.path x → z ≠ x →
      c.height s z < c.height s x ∧
      (c.height s z + 1 = c.height s x → ¬ Adj A z x) ∧
      ∃ w ∈ s.path x, Pending s w ∧ s.parent w = z from this _ _ clean le_rfl lab mem ne
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro v cl bound lv m diff
    rcases a.route v lv cl with base|⟨w,b,p,par,lb,path,lev,out⟩
    · simp [base.1,diff] at m
    rw [path] at m ⊢
    by_cases e : z = b
    · subst z
      exact ⟨by omega,fun _ => out,w,by simp,p,par⟩
    have nz : z ≠ w := fun he => Bool.noConfusion (lz.symm.trans (he ▸ p.2))
    have prior : z ∈ s.path b := by simpa [diff,nz] using m
    obtain ⟨lt,_,u,mu,pu,eu⟩ := ih (c.height s b) (by omega) b
      (fun w hw => cl _ (by rw [path]; exact List.mem_append_left _ hw)) le_rfl lb prior e
    exact ⟨by omega,by intro; omega,u,List.mem_append_left _ mu,pu,eu⟩

structure CleanHit (c : Config V) (A : V → V → F) (s : State V F) (k : ℕ) (x y : V) : Prop where
  reg : c.Region A s
  cx : CleanPath s x
  cy : CleanPath s y
  forest : Forest s
  core : c.Core s
  entry : Entry s
  active : s.Available
  diff : ∀ u ∈ s.path x, u ∉ s.path y
  lx : s.labeled x = true
  ly : s.labeled y = true
  high : c.height s x = k+1
  low : c.height s y = k
  edge : Adj s.A x y
  least : c.model.Bound s k

theorem CleanHit.clear (a : c.CleanHit A s k x y) (m : zone s x y z) : Clear s z :=
  m.elim (a.cx z) (a.cy z)

theorem CleanHit.cost (a : c.CleanHit A s k x y) (mu : zone s x y u) (lu : s.labeled u = true)
    (lv : s.labeled v = true) (e : Adj s.A u v) :
    2*k+1 ≤ c.height s u + c.height s v := by
  have ne : u ≠ v := fun h => a.core.bi.flip e (congrArg c.base h)
  have diff : s.block u ≠ s.block v := by
    intro eq
    have h := (a.forest.tracked.names.two _ _ lu lv ne eq).2.2
    simp [(a.clear mu).1,lu] at h
  obtain ⟨p,hp⟩ := (a.active u lu).resolve_right fun h => diff (h _ e)
  obtain ⟨q,hq⟩ := (a.active v lv).resolve_right fun h => diff.symm (h _ e.symm)
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hq
  have eu : c.height s u = p := (a.core.ord.slots _ i u hi).2
  have ev : c.height s v = q := (a.core.ord.slots _ j v hj).2
  rw [eu,ev]
  rcases le_total q p with h|h
  · exact a.least p i q j ⟨h,u,v,hi,hj,edge_iff.mpr e,bne_iff_ne.mpr diff⟩
  · rw [Nat.add_comm p q]
    exact a.least q j p i ⟨h,v,u,hj,hi,edge_iff.mpr e.symm,bne_iff_ne.mpr diff.symm⟩

theorem CleanHit.level (a : c.CleanHit A s k x y) (lu : s.labeled u = true)
    (mem : zone s x y u) (ne : u ≠ x) :
    c.height s u ≤ k ∧ (c.height s u = k → Adj s.A u x → u = y) := by
  have hi := a.high
  have lo := a.low
  rcases mem with h|h
  · obtain ⟨lt,no,_⟩ := a.reg.child a.cx a.lx h lu ne
    exact ⟨by omega,fun eq e => (no (by omega)
      ((a.reg.adj (a.cx _ h) (a.cx _ (a.forest.walks.last a.lx))).mp e)).elim⟩
  · by_cases eq : u = y
    · subst u
      exact ⟨lo.le,fun _ _ => rfl⟩
    · have lt := (a.reg.child a.cy a.ly h lu eq).1
      exact ⟨by omega,by intro; omega⟩

theorem CleanHit.ends (a : c.CleanHit A s k x y) (lu : s.labeled u = true)
    (lv : s.labeled v = true) (mu : zone s x y u) (mv : zone s x y v)
    (e : Adj s.A u v) : u = x ∧ v = y ∨ u = y ∧ v = x := by
  have cost := a.cost mu lu lv e
  have hi := a.high
  have ne : u ≠ v := fun h => a.core.bi.flip e (congrArg c.base h)
  by_cases h : u = x
  · subst u
    obtain ⟨le,eq⟩ := a.level lv mv ne.symm
    exact .inl ⟨rfl,eq (by omega) e.symm⟩
  obtain ⟨le,eq⟩ := a.level lu mu h
  by_cases f : v = x
  · subst v
    exact .inr ⟨eq (by omega) e,rfl⟩
  · have := (a.level lv mv f).1
    omega

theorem cleanHit_of_data (a : c.Region A s) (cx : CleanPath s x) (cy : CleanPath s y)
    (forest : Forest s) (orig : Origins s)
    (core : c.Core s) (entry : Entry s) (data : c.StageData s)
    (hit : c.model.Hit P s k x y) : c.CleanHit A s k x y := by
  obtain ⟨_,_,_,b,facts,age⟩ := data
  obtain ⟨_,_,edge,sep,diff,h,i,q,j,hi,lo,_,_,small,big,sum,least⟩ := hit
  have le := b.1 h i q j ⟨by omega,x,y,hi,lo,edge,sep⟩
  obtain ⟨lx,ex⟩ := core.ord.slots _ _ _ hi
  obtain ⟨ly,ey⟩ := core.ord.slots _ _ _ lo
  change c.height s x = h at ex
  change c.height s y = q at ey
  have bound : h ≤ k+1 := by
    rcases a.route x lx cx with base|⟨z,u,p,par,_,_,e,_⟩
    · have := base.2
      omega
    · have := age z p.1
      rw [par] at this
      omega
  have heads : (s.path x).head? ≠ (s.path y).head? := by simpa [model,interface] using diff
  exact ⟨a,cx,cy,forest,core,entry,facts.active,(forest.walks.path _ lx).different
    (forest.walks.path _ ly) (forest.simple _ ly) core orig heads,lx,ly,
    by omega,by omega,edge_iff.mp edge,fun _ _ _ _ e => sum.ge.trans (least _ _ _ _ e)⟩

theorem CleanHit.parent (a : c.CleanHit A s k x y) (m : zone s x y z)
    (l : s.labeled z = false) :
    Pending s z ∧ s.labeled (s.parent z) = true ∧ zone s x y (s.parent z) ∧
      s.parent z ≠ x ∧ s.parent z ≠ y := by
  have pend : Pending s z := by
    have vis := (a.forest.tracked.table.paths x).add (a.forest.tracked.table.paths y)
    exact ⟨(vis _ (List.mem_append.mpr m)).resolve_right (by simp [l]),l⟩
  refine ⟨pend,a.core.ord.pred _ pend.1,?_⟩
  rcases m with h|h
  · obtain ⟨mem,ne⟩ := a.forest.parent_mem a.entry a.lx h l
    exact ⟨.inl mem,ne,fun e => a.diff _ mem (e.symm ▸ a.forest.walks.last a.ly)⟩
  · obtain ⟨mem,ne⟩ := a.forest.parent_mem a.entry a.ly h l
    exact ⟨.inr mem,fun e => a.diff _ (e.symm ▸ a.forest.walks.last a.lx) mem,ne⟩

theorem CleanHit.injective (a : c.CleanHit A s k x y) (mz : zone s x y z)
    (mw : zone s x y w) (pz : Pending s z) (pw : Pending s w)
    (eq : s.parent z = s.parent w) : z = w := by
  have same (v) (lv : s.labeled v = true) (hz : z ∈ s.path v) (hw : w ∈ s.path v) :
      z = w := by
    obtain ⟨_,e⟩ := a.entry.path _ lv _ pz hz
    obtain ⟨_,d⟩ := a.entry.path _ lv _ pw hw
    rw [eq] at e
    exact (List.cons.inj (List.append_cancel_left (e.symm.trans d))).1
  rcases mz with h|h <;> rcases mw with g|g
  · exact same _ a.lx h g
  · have m := (a.forest.parent_mem a.entry a.lx h pz.2).1
    rw [eq] at m
    exact (a.diff _ m (a.forest.parent_mem a.entry a.ly g pw.2).1).elim
  · have m := (a.forest.parent_mem a.entry a.ly h pz.2).1
    rw [eq] at m
    exact (a.diff _ (a.forest.parent_mem a.entry a.lx g pw.2).1 m).elim
  · exact same _ a.ly h g

theorem CleanHit.smaller (a : c.CleanHit A s k x y) (mz : zone s x y z)
    (mw : zone s x y w) (lz : s.labeled z = false)
    (ne : w ≠ z) (e : Adj s.A (s.parent z) w) :
    s.labeled w = false ∧ c.rank s (s.parent w) < c.rank s (s.parent z) := by
  obtain ⟨pz,lp,mp,nx,ny⟩ := a.parent mz lz
  have lw : s.labeled w = false := by
    apply Bool.eq_false_iff.mpr
    intro l
    rcases a.ends lp l mp mw e with h|h
    · exact nx h.1
    · exact ny h.1
  obtain ⟨pw,lw',_⟩ := a.parent mw lw
  have le : c.rank s (s.parent w) ≤ c.rank s (s.parent z) :=
    a.core.ord.so1 _ _ pw.1 lp e.symm
  exact ⟨lw,lt_of_le_of_ne le fun eq => ne
    (a.injective mw mz pw pz (a.core.ord.unique _ _ lw' lp eq))⟩

open Finset
theorem CleanHit.empty (a : c.CleanHit A s k x y) {S : Finset V}
    (sub : ∀ z ∈ S, zone s x y z)
    (closed : ∀ z ∈ S, ∀ u, zone s x y u → Adj s.A u z →
      ∃ w ∈ S, w ≠ z ∧ Adj s.A u w) : S = ∅ := by
  have lab (v) (hv : v ∈ S) : s.labeled v = true := by
    by_contra! fail
    let D := S.filter (fun z => s.labeled z = false)
    have non : D.Nonempty := ⟨v,mem_filter.mpr ⟨hv,Bool.eq_false_iff.mpr fail⟩⟩
    obtain ⟨z,hz,least⟩ := D.exists_min_image (fun w => c.rank s (s.parent w)) non
    obtain ⟨mem,lz⟩ := mem_filter.mp hz
    obtain ⟨pz,_,mp,_⟩ := a.parent (sub _ mem) lz
    obtain ⟨w,hw,diff,e⟩ := closed _ mem _ mp (a.entry.edge _ pz).symm
    obtain ⟨lw,lt⟩ := a.smaller (sub _ mem) (sub _ hw) lz diff e
    exact lt.not_ge (least w (mem_filter.mpr ⟨hw,lw⟩))
  by_contra ne
  obtain ⟨v,hv,greatest⟩ := S.exists_max_image (c.rank s) (nonempty_iff_ne_empty.mpr ne)
  have lv := lab _ hv
  have diff : x ≠ y := fun e => a.core.bi.flip a.edge (congrArg c.base e)
  by_cases nx : v = x
  · subst v
    have my : zone s x y y := .inr (a.forest.walks.last a.ly)
    obtain ⟨w,hw,ne,e⟩ := closed _ hv _ my a.edge.symm
    exact (a.ends a.ly (lab _ hw) my (sub _ hw) e).elim
      (fun b => diff b.1.symm) (fun b => ne b.2)
  by_cases ny : v = y
  · subst v
    have mx : zone s x y x := .inl (a.forest.walks.last a.lx)
    obtain ⟨w,hw,ne,e⟩ := closed _ hv _ mx a.edge
    exact (a.ends a.lx (lab _ hw) mx (sub _ hw) e).elim
      (fun b => ne b.2) (fun b => diff b.1)
  have child : ∃ z, zone s x y z ∧ Pending s z ∧ s.parent z = v := by
    rcases sub _ hv with h|h
    · obtain ⟨z,m,p,e⟩ := (a.reg.child a.cx a.lx h lv nx).2.2
      exact ⟨z,.inl m,p,e⟩
    · obtain ⟨z,m,p,e⟩ := (a.reg.child a.cy a.ly h lv ny).2.2
      exact ⟨z,.inr m,p,e⟩
  obtain ⟨z,m,p,par⟩ := child
  have edge := a.entry.edge _ p
  rw [par] at edge
  obtain ⟨w,hw,dw,e⟩ := closed _ hv _ m edge
  have le : c.rank s (s.parent z) ≤ c.rank s w := a.core.ord.so1 _ _ p.1 (lab _ hw) e
  rw [par] at le
  exact dw (a.core.ord.unique _ _ (lab _ hw) lv (le_antisymm (greatest w hw) le))

end UMP.HI.Config
