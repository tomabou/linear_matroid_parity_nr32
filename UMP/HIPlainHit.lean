import UMP.HIPlainPath

/-! # Only the two endpoints can form a labeled edge on the two paths -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {k m : ℕ} {x y z u : V} {f : Fork V}
    {P : State V F → Prop} {A : V → V → F}

variable {v w : V}

def zone (s : State V F) (x y z : V) := z ∈ s.path x ∨ z ∈ s.path y

structure PlainHit (c : Config V) (s : State V F) (k : ℕ) (x y : V) : Prop where
  plain : c.Plain s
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

theorem PlainHit.cost (a : c.PlainHit s k x y) (lu : s.labeled u = true)
    (lv : s.labeled v = true) (e : Adj s.A u v) :
    2*k+1 ≤ c.height s u + c.height s v := by
  have ne : u ≠ v := fun h => a.core.bi.flip e (congrArg c.base h)
  have diff := a.plain.apart a.forest lu lv ne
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

theorem PlainHit.level (a : c.PlainHit s k x y) (lu : s.labeled u = true)
    (mem : zone s x y u) (ne : u ≠ x) :
    c.height s u ≤ k ∧ (c.height s u = k → Adj s.A u x → u = y) := by
  have hi := a.high
  have lo := a.low
  rcases mem with h|h
  · obtain ⟨lt,no,_⟩ := a.plain.child a.lx h lu ne
    exact ⟨by omega,fun eq e => (no (by omega) e).elim⟩
  · by_cases eq : u = y
    · subst u
      exact ⟨lo.le,fun _ _ => rfl⟩
    · have lt := (a.plain.child a.ly h lu eq).1
      exact ⟨by omega,by intro; omega⟩

theorem PlainHit.ends (a : c.PlainHit s k x y) (lu : s.labeled u = true)
    (lv : s.labeled v = true) (mu : zone s x y u) (mv : zone s x y v)
    (e : Adj s.A u v) : u = x ∧ v = y ∨ u = y ∧ v = x := by
  have cost := a.cost lu lv e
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

theorem plainHit_of_data (a : c.Plain s) (forest : Forest s) (orig : Origins s)
    (core : c.Core s) (entry : Entry s) (data : c.StageData s)
    (hit : c.model.Hit P s k x y) : c.PlainHit s k x y := by
  obtain ⟨_,_,_,b,facts,age⟩ := data
  obtain ⟨_,_,edge,sep,diff,h,i,q,j,hi,lo,_,_,small,big,sum,least⟩ := hit
  have le := b.1 h i q j ⟨by omega,x,y,hi,lo,edge,sep⟩
  obtain ⟨lx,ex⟩ := core.ord.slots _ _ _ hi
  obtain ⟨ly,ey⟩ := core.ord.slots _ _ _ lo
  change c.height s x = h at ex
  change c.height s y = q at ey
  have bound : h ≤ k+1 := by
    rcases a.2 x lx with base|⟨z,u,p,par,_,_,e,_⟩
    · have := base.2
      omega
    · have := age z p.1
      rw [par] at this
      omega
  have heads : (s.path x).head? ≠ (s.path y).head? := by simpa [model,interface] using diff
  exact ⟨a,forest,core,entry,facts.active,(forest.walks.path _ lx).different
    (forest.walks.path _ ly) (forest.simple _ ly) core orig heads,lx,ly,
    by omega,by omega,edge_iff.mp edge,fun _ _ _ _ e => sum.ge.trans (least _ _ _ _ e)⟩

end UMP.HI.Config
