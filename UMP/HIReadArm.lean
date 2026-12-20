import UMP.HIReadReuse
import UMP.HIConstructMerge

/-! # Fresh-arm registration, predecessor ages and first-cut stamps -/

namespace UMP.HI.Config
open Model

variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
  {c : Config V} {s : State V F} {k h i j : ℕ} {x y z g : V} {f : Fork V}

namespace NewArm

variable (m : c.NewArm s f g) (core : c.Local s) (sp : c.Space s)
  (r : c.Route s x y f)

include m core sp r

theorem register :
    let d := c.step s f g
    s.Register (c.insertArm s k x y f d) k d.inside d.bud := by
  let d := c.step s f g
  let p := s.pivot d
  have v := m.valid core.toCore sp
  have idle : s.known d.bud = false := sp.free _
  have diff : d.bud ≠ d.tip := fun eq => v.preserved.flip v.bud_tip (congrArg c.base eq)
  have skip : d.bud ∉ f.arms := fun mem =>
    Bool.noConfusion (idle.symm.trans (r.known _ (f.contains s mem)))
  have unl : s.labeled d.bud = false := sp.spare _
  change s.Register (c.insertArm s k x y f d) k d.inside d.bud
  refine ⟨rfl,rfl,rfl,core.whole sp (fun _ _ e => f.whole s e),?_,v.b,?_,?_,?_,?_⟩
  · intro z eq
    rw [(core.single_name idle _).mp eq]
    exact v.b
  · simp [Pending,insertArm,State.join,State.install,State.batch_mem,
      State.pivot,skip,diff,unl]
  · intro z lz
    simp [insertArm,State.join,State.install,State.pivot,lz]
  · intro z inside nb
    by_cases tip : z = d.tip
    · simp [insertArm,State.join,State.install,State.pivot,tip]
    by_cases prior : s.labeled z = true
    · simp [insertArm,State.join,State.install,State.pivot,prior]
    have old : d.old z := ⟨nb,tip⟩
    have inz : f.inside s z = true := (make_old old).symm.trans inside
    have arm := m.entry z inz (Bool.eq_false_iff.mpr prior)
    have mem : z ∈ p.batch c f :=
      State.batch_mem.mpr ⟨arm,by simp [p,State.pivot,tip,prior]⟩
    exact (State.install_new (c := c) (paths := p.armsPath f x y) (ret := some (d.g,d.bud)) mem).2.1
  · intro z out pend
    have old := v.outside out
    have miss : z ∉ f.arms := fun mem =>
      Bool.noConfusion (out.symm.trans (m.inside (f.contains s mem)))
    have nt : z ≠ d.tip := old.2
    simp [Pending,insertArm,State.join,State.install,State.batch_mem,
      State.pivot,miss,nt,pend.1,pend.2]

theorem pivot_data (retired : ∀ z, s.retired z = true → s.labeled z = true) :
    let d := c.step s f g
    c.PivotData s (c.insertArm s k x y f d) k d := by
  let d := c.step s f g
  let p := s.pivot d
  have v := m.valid core.toCore sp
  change c.PivotData s (c.insertArm s k x y f d) k d
  refine ⟨m.register core sp r,v,rfl,m.splice.extend,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    simp [insertArm,State.join,State.install,State.pivot,hz]
  · simp [insertArm,State.join,State.install,State.pivot,State.redirect]
  · intro z out
    have old : d.old z := v.outside out
    simp [insertArm,State.join,State.install,State.pivot,State.redirect,old.1,old.2,out]
    rw [beq_eq_false_iff_ne.mpr old.1,beq_eq_false_iff_ne.mpr old.2]
    simp
  · exact fun _ old => State.Listed.push rfl old
  · intro z hz nl nt ng
    have l : p.labeled z = false := by simp [p,State.pivot,nl,nt]
    have mem : z ∈ p.batch c f := by
      change (p.labeled z || (p.batch c f).contains z) = true at hz
      simpa [l] using hz
    have idle : s.retired z = false := Bool.eq_false_iff.mpr
      (fun h => Bool.noConfusion (nl.symm.trans (retired z h)))
    have live : z ∈ p.live (p.batch c f) := by
      exact List.mem_filter.mpr ⟨mem,by simp [p,State.pivot,idle,ng]⟩
    exact ⟨_,VL.mem_push.mpr (.inr ⟨live,rfl⟩)⟩
  · have free : s.known d.tip = false := sp.free _
    exact fun e => v.old_g.2 (core.single _ free _ e.symm)

theorem advance (a : c.Facts k s)
    (retired : ∀ z, s.retired z = true → s.labeled z = true) (hh : h ≤ 2*k+1)
    (high : c.model.vl s h i = some x) (low : c.model.vl s (2*k+1-h) j = some y) :
    let t := c.insertArm s k x y f (c.step s f g)
    c.Facts k t ∧ Frame.Move c.model s (c.view s) k (c.view t) := by
  let d := c.step s f g
  let p := s.pivot d
  let t := c.insertArm s k x y f d
  obtain ⟨lx,ex⟩ := core.ord.slots _ _ _ high
  obtain ⟨ly,ey⟩ := core.ord.slots _ _ _ low
  have top : Path.At c.real (p.path x) h := ex ▸ core.pivot_mass m.splice lx
  have bot : Path.At c.real (p.path y) (2*k+1-h) := ey ▸ core.pivot_mass m.splice ly
  have data := m.pivot_data (k := k) core sp r retired
  apply data.advance core.ord _ a
  refine .ordinary m.branch ?_
  intro z oz hz
  apply r.grant (t := t) a.age hh top bot (fun _ l => data.extension.prior l)
  intro miss
  have inside := (make_old oz).symm.trans (State.in_cut.mp hz).1
  have arm := m.entry z inside miss
  have label : s.labeled (chosen f x y z) = true := by
    unfold chosen
    split
    · exact lx
    · exact ly
  have mem : z ∈ p.batch c f :=
    State.batch_mem.mpr ⟨arm,by simp [p,d,State.pivot,miss,oz.2]⟩
  exact ⟨arm,r.after m.splice m.same rfl ⟨arm,miss⟩ oz label,
    (State.install_new (c := c) (paths := p.armsPath f x y) (ret := some (d.g,d.bud)) mem).1⟩

end NewArm
end UMP.HI.Config
