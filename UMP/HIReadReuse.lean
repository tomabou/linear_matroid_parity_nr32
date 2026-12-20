import UMP.HIReadGrow
import UMP.HIConstructArms

/-!
# Step 4 and the inherited-bud branch

An old arm split and the two input masses suffice to recover the
grant even for a vertex omitted from the active list. Registration
uses the old bud as representative. The two scanned endpoints certify
that the new cut was absent from the old family.
-/

namespace UMP.HI.Config
open Model

variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
  {c : Config V} {s t w : State V F} {k h i j : ℕ} {x y z : V} {f : Fork V}

omit [Fintype V] [DecidableEq F] in
theorem Route.grant (r : c.Route s x y f) (age : c.Age s k) (hh : h ≤ 2*k+1)
    (high : Path.At c.real (w.path x) h) (low : Path.At c.real (w.path y) (2*k+1-h))
    (stable : ∀ z, s.labeled z = true → c.height t z = c.height s z)
    (fresh : s.labeled z = false → z ∈ f.arms ∧
      split c.real (w.path (chosen f x y z)) z (c.height s (s.parent z)) ∧
      t.path z = w.armsPath f x y z) :
    (c.view s).Grant (c.view t) k z := by
  refine ⟨stable z,?_⟩
  intro old
  have miss : s.labeled z = false := Bool.eq_false_iff.mpr old
  obtain ⟨mem,⟨a,b,eq,fr,m⟩,path⟩ := fresh miss
  have known := r.known z (f.contains s mem)
  refine ⟨known,age z ⟨known,miss⟩,?_⟩
  change Path.level c.real (t.path z) = 2*k+1-c.height s (s.parent z)
  rw [path]
  by_cases onHigh : z ∈ f.high
  · simp only [chosen,onHigh,ite_true] at eq
    rw [eq] at high
    simp only [State.armsPath,onHigh,ite_true,eq]
    have := (Path.Turn.of_split fr m high low).upper.2
    omega
  · simp only [chosen,ite_eq_right onHigh] at eq
    rw [eq] at low
    simp only [State.armsPath,ite_eq_right onHigh,eq]
    have := (Path.Turn.of_split fr m low high).upper.2
    omega

/-- The old maximal block supplies the pending bud. Every other
unlabeled vertex in the union is encountered on one of the two arms. -/
structure Inherit (s : State V F) (f : Fork V) : Prop where
  different : f.left ≠ f.right
  pending : Pending s (s.bud f.left)
  same : s.block (s.bud f.left) = s.block f.left
  name : s.block f.left = s.bud f.left
  skip : s.bud f.left ∉ f.arms
  entry : ∀ z, f.inside s z = true → z ≠ s.bud f.left → s.labeled z = false → z ∈ f.arms

omit [Field F] [DecidableEq F] in
theorem Inherit.register (a : Inherit s f) (c : Config V) (k : ℕ) (x y : V) :
    s.Register (c.reuse s k x y f) k (f.inside s) (s.bud f.left) := by
  have ins : f.inside s (s.bud f.left) = true := by
    rw [f.whole s a.same]
    simp [Fork.inside,Fork.seeds,a.different]
  refine ⟨rfl,rfl,rfl,fun _ _ => f.whole s,?_,ins,?_,?_,?_,?_⟩
  · intro z eq
    exact (f.whole _ (eq.trans (a.same.trans a.name).symm)).trans ins
  · exact ⟨a.pending.1, by simp [reuse,State.join,State.install,State.batch_mem,a.skip,a.pending.2]⟩
  · intro z hz
    simp [reuse,State.join,State.install,hz]
  · intro z hz ne
    cases old : s.labeled z with
    | true => simp [reuse,State.join,State.install,old]
    | false =>
      have mem : z ∈ s.batch c f := State.batch_mem.mpr ⟨a.entry z hz ne old,old⟩
      simp [reuse,State.join,State.install,mem]
  · intro z out pend
    have miss : z ∉ f.arms := fun m => Bool.noConfusion (out.symm.trans (f.contains s m))
    exact ⟨pend.1,by simp [reuse,State.join,State.install,pend.2,State.batch_mem,miss]⟩

theorem Local.reuse (core : c.Local s) (facts : c.Facts k s)
    (retired : ∀ z, s.retired z = true → s.labeled z = true)
    (r : c.Route s x y f) (a : Inherit s f)
    (same : s.block f.left = s.block f.right)
    (hh : h ≤ 2*k+1) (high : c.model.vl s h i = some x)
    (low : c.model.vl s (2*k+1-h) j = some y) (ne : s.block x ≠ s.block y) :
    let t := c.reuse s k x y f
    c.Facts k t ∧ Frame.Move c.model s (c.view s) k (c.view t) := by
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
  have keep : ∀ z w, s.block z = s.block w → t.block z = t.block w :=
    fun _ _ eq => Classical.byContradiction fun apart => reg.apart apart eq
  have add : ∀ z, t.labeled z = true → s.labeled z = false → t.Listed z := by
    intro z hz lz
    have live := Bool.eq_false_iff.mpr (fun e => Bool.noConfusion (lz.symm.trans (retired z e)))
    have mem : z ∈ s.batch c f := by simpa [t,Config.reuse,State.join,State.install,lz] using hz
    have batch : z ∈ s.live (s.batch c f) := by simp [State.live,mem,live]
    exact ⟨_,VL.mem_push.mpr (.inr ⟨batch,rfl⟩)⟩
  have nx : x ≠ s.bud f.left := fun eq => Bool.noConfusion
    ((eq ▸ lx : s.labeled (s.bud f.left) = true).symm.trans a.pending.2)
  have ny : y ≠ s.bud f.left := fun eq => Bool.noConfusion
    ((eq ▸ ly : s.labeled (s.bud f.left) = true).symm.trans a.pending.2)
  have bigger := reg.enlarge (c := c) facts.blocks (State.in_cut.mpr ⟨r.left,nx⟩)
    (State.in_cut.mpr ⟨r.right same a.different,ny⟩) ne
  constructor
  · exact facts.same core.ord.pred rfl stable reg.keep (fun _ p => p)
      (fun _ p => .inl ⟨p.1,rfl⟩) (reg.blocks facts.blocks)
      (facts.active.same rfl (fun _ old => State.Listed.push rfl old) keep add)
  · rw [reg.add c]
    apply Frame.Move.reuse (c.tree t) _ bigger stable
    intro z hz
    apply r.grant (t := t) facts.age hh top bot stable
    intro lz
    obtain ⟨inMask,notBud⟩ := State.in_cut.mp hz
    have arm := a.entry z inMask notBud lz
    have mem : z ∈ s.batch c f := State.batch_mem.mpr ⟨arm,lz⟩
    exact ⟨arm,r.before ⟨arm,lz⟩,(State.install_new (c := c) (ret := none)
      (paths := s.armsPath f x y) mem).1⟩

end UMP.HI.Config
