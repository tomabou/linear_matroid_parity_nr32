import UMP.HIStampArms
import UMP.HIReadArm

/-!
# Endpoint transitions obtained from the executable HI operations

The hypotheses in each case refer to the old state and the scan that
has just succeeded. Levels, the new cut and the first common stamps are
computed by the action.
-/

namespace UMP.HI.Config
open Model Model.Frame Finset

variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {E : Finset (V × V)} {k h i j : ℕ}
    {x y g : V} {f : Fork V}

def StampStep (c : Config V) (E : Finset (V × V)) (s : State V F) (k : ℕ)
    (t : State V F) :=
  ∃ H, Update (c.view s) (c.view t) k c.roots.toFinset E s.dummy t.dummy H

theorem Lines.grow (p : c.Lines E) (st : c.Marked E s) (links : c.Connected s E)
    (a : c.Local s) (sp : c.Space s) (bl : s.Blocks c.base)
    (high : c.model.vl s k i = some x) (input : (c.model (F := F)).input j = some y)
    (free : c.model.unseen s y = true) (edge : c.model.edge s x y = true) :
    c.StampStep E s k (c.discover s k x y (c.model.edge s x (c.mate y))) := by
  obtain ⟨old,level⟩ := a.ord.slots k i x high
  obtain ⟨v,_,_,orig⟩ := a.virgin input free
  have hy : y ∈ c.input := List.mem_of_getElem? input
  have blank (z) (hz : (c.model (F := F)).line y z) : (c.view s).Blank z := by
    obtain ⟨n,l⟩ := v.fresh z hz
    exact ⟨Bool.eq_false_iff.mp n,Bool.eq_false_iff.mp l⟩
  have gr : c.Growth s k x y :=
    ⟨⟨blank _ (.inl rfl),blank _ (.inr rfl)⟩,p.distinct y hy,orig,level,old,a.ord.pred⟩
  cases eq : c.model.edge s x (c.mate y) with
  | false => exact ⟨_,gr.update p.paired (p.inv y hy)⟩
  | true =>
    have data := immediate_data (k := k) (u := x) (d := c.make s x y (c.pair y))
      a sp v rfl old (edge_iff.mp edge) (edge_iff.mp eq)
    exact ⟨_,gr.immediate_update st p (p.inv y hy) links sp a.ord bl data rfl⟩

theorem stamp_reuse (core : c.Local s) (links : c.Connected s E) (facts : c.Facts k s)
    (r : c.Route s x y f) (a : Inherit s f) (shared : Shared s E f)
    (same : s.block f.left = s.block f.right)
    (hh : h ≤ 2*k+1) (high : c.model.vl s h i = some x)
    (low : c.model.vl s (2*k+1-h) j = some y) (ne : s.block x ≠ s.block y) :
    c.StampStep E s k (c.reuse s k x y f) := by
  let t := c.reuse s k x y f
  have reg := a.register c k x y
  obtain ⟨lx,ex⟩ := core.ord.slots _ _ _ high
  obtain ⟨ly,ey⟩ := core.ord.slots _ _ _ low
  have top : Path.At c.real (s.path x) h := ex ▸ core.mass x lx
  have bot : Path.At c.real (s.path y) (2*k+1-h) := ey ▸ core.mass y ly
  have stable : ∀ z, s.labeled z = true → c.height t z = c.height s z := by
    intro z lz
    exact congrArg (Path.level c.real) (State.install_old (c := c)
      (paths := s.armsPath f x y) (ret := none) (State.old_batch (c := c) (f := f) lz)).1
  have nx : x ≠ s.bud f.left := fun eq => Bool.noConfusion
    ((eq ▸ lx : s.labeled (s.bud f.left) = true).symm.trans a.pending.2)
  have ny : y ≠ s.bud f.left := fun eq => Bool.noConfusion
    ((eq ▸ ly : s.labeled (s.bud f.left) = true).symm.trans a.pending.2)
  have bigger := reg.enlarge (c := c) facts.blocks (State.in_cut.mpr ⟨r.left,nx⟩)
    (State.in_cut.mpr ⟨r.right same a.different,ny⟩) ne
  refine ⟨_,reuse_update links core.ord r.known shared reg bigger ?_⟩
  intro z hz
  apply r.grant (t := t) facts.age hh top bot stable
  intro lz
  obtain ⟨inMask,notBud⟩ := State.in_cut.mp hz
  have arm := a.entry z inMask notBud lz
  have mem : z ∈ s.batch c f := State.batch_mem.mpr ⟨arm,lz⟩
  exact ⟨arm,r.before ⟨arm,lz⟩,(State.install_new (c := c) (ret := none)
    (paths := s.armsPath f x y) mem).1⟩

theorem Lines.inserted (p : c.Lines E) (st : c.Marked E s) (links : c.Connected s E)
    (core : c.Local s) (sp : c.Space s) (a : c.Facts k s)
    (r : c.Route s x y f) (m : c.NewArm s f g)
    (retired : ∀ z, s.retired z = true → s.labeled z = true) (hh : h ≤ 2*k+1)
    (high : c.model.vl s h i = some x) (low : c.model.vl s (2*k+1-h) j = some y) :
    c.StampStep E s k (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let w := s.pivot d
  let t := c.insertArm s k x y f d
  obtain ⟨lx,ex⟩ := core.ord.slots _ _ _ high
  obtain ⟨ly,ey⟩ := core.ord.slots _ _ _ low
  have top : Path.At c.real (w.path x) h := ex ▸ core.pivot_mass m.splice lx
  have bot : Path.At c.real (w.path y) (2*k+1-h) := ey ▸ core.pivot_mass m.splice ly
  have data := m.pivot_data (k := k) core sp r retired
  refine ⟨_,PivotData.arms st links (p.allocated sp) core.ord a.blocks r.known data
    (fun _ old => make_old old) ?_⟩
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
  have mem : z ∈ w.batch c f :=
    State.batch_mem.mpr ⟨arm,by simp [w,d,State.pivot,miss,oz.2]⟩
  exact ⟨arm,r.after m.splice m.same rfl ⟨arm,miss⟩ oz label,
    (State.install_new (c := c) (paths := w.armsPath f x y) (ret := some (d.g,d.bud)) mem).1⟩

end UMP.HI.Config
