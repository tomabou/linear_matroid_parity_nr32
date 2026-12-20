import UMP.HIStampInstant

/-!
# Both types of ordinary blossom

A suffix mask contains only known vertices and is a union of old
blocks. Every original line therefore has equal membership at its
two endpoints. Installation of the two arms leaves all undiscovered
lines unchanged. An inherited bud can name the same split dummy as a
previous cut.
-/

namespace UMP.HI.Config
open Model Model.Frame Finset

variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
    {c : Config V} {s : State V F} {E : Finset (V × V)} {k : ℕ}
    {x y : V} {d : Step2 V} {f : Fork V}

def ActiveArm (s : State V F) (f : Fork V) : Prop :=
  ∀ x, f.inside s x = true → s.known x = true

omit [DecidableEq F] [Fintype V] [Field F] in
theorem ActiveArm.missed (on : ActiveArm s f) (hx : s.known x ≠ true) :
    f.inside s x = false ∧ x ∉ f.arms :=
  ⟨Bool.eq_false_iff.mpr (mt (on x) hx),fun h => hx (on _ (f.contains s h))⟩

omit [DecidableEq F] [Fintype V] [Field F] in
theorem Connected.uniform (h : c.Connected s E) (on : ActiveArm s f) {e} (he : e ∈ E) :
    f.inside s e.1 = f.inside s e.2 := by
  by_cases known : s.known e.1 = true ∨ s.known e.2 = true
  · exact f.whole s (h.real e he known)
  · obtain ⟨a,b⟩ := not_or.mp known
    exact (on.missed a).1.trans (on.missed b).1.symm

theorem PivotData.arms (st : c.Marked E s) (links : c.Connected s E)
    (fresh : Allocated s E d) (ord : c.model.Ordered s s.A (c.tree s))
    (bl : s.Blocks c.base) (on : ActiveArm s f)
    (r : c.PivotData s (c.insertArm s k x y f d) k d)
    (mask : ∀ z, d.old z → d.inside z = f.inside s z)
    (grant : ∀ z, d.old z → z ∈ cut d.inside d.bud →
      Frame.Grant (c.view s) (c.view (c.insertArm s k x y f d)) k z) :
    Update (c.view s) (c.view (c.insertArm s k x y f d)) k c.roots.toFinset
      E s.dummy (c.insertArm s k x y f d).dummy (cut d.inside d.bud) := by
  refine ⟨r.stamp_change ord bl fresh.active (fun z h hz _ => grant z h hz),
    r.stamp_whole st links fresh rfl ?_ ?_,subset_insert _ _,?_,?_⟩
  · intro z hz
    have lab := (Stamps.roots st z (List.mem_toFinset.mpr hz)).1
    rw [mask z (r.extension.fresh _ lab)]
    exact (on.missed (Bool.eq_false_iff.mp (links.roots _ hz))).1
  · intro e he
    rw [mask _ (fresh.real _ he).1,mask _ (fresh.real _ he).2]
    exact links.uniform on he
  · intro e he hn
    obtain rfl := (mem_insert.mp he).resolve_right hn
    exact r.stamp_insert bl
  · have untouched (z) (old : d.old z) (b : (c.view s).Blank z) :
        (c.view (c.insertArm s k x y f d)).Blank z ∧ z ∉ cut d.inside d.bud := by
      have nk : s.known z ≠ true := b.1
      have nl : s.labeled z ≠ true := b.2
      obtain ⟨out,absent⟩ := on.missed nk
      have ext := (mask _ old).trans out
      refine ⟨?_,fun h => Bool.noConfusion (ext.symm.trans (State.in_cut.mp h).1)⟩
      simp [Blank,view,tree,insertArm,State.join,State.install,State.pivot,
        old.1,old.2,nk,nl,State.batch_mem,absent]
    intro e he a b
    exact .inl ⟨(untouched _ (fresh.real _ he).1 a).1,untouched _ (fresh.real _ he).2 b⟩

/-- Membership data at the common block in a shared-bud merger. -/
structure Shared (s : State V F) (E : Finset (V × V)) (f : Fork V) : Prop where
  named : (s.tip f.left,s.bud f.left) ∈ s.dummy
  tip_ne : s.tip f.left ≠ s.bud f.left
  tip_in : f.inside s (s.tip f.left) = true
  real : ∀ e ∈ E, e.1 ≠ s.bud f.left ∧ e.2 ≠ s.bud f.left
  unique : ∀ q ∈ s.dummy, q ≠ (s.tip f.left,s.bud f.left) →
    q.1 ≠ s.bud f.left ∧ q.2 ≠ s.bud f.left

theorem reuse_update (links : c.Connected s E) (ord : c.model.Ordered s s.A (c.tree s))
    (on : ActiveArm s f) (shared : Shared s E f)
    (reg : s.Register (c.reuse s k x y f) k (f.inside s) (s.bud f.left))
    (en : (c.view s).Enlarge (cut (f.inside s) (s.bud f.left)))
    (grant : ∀ z ∈ cut (f.inside s) (s.bud f.left),
      Frame.Grant (c.view s) (c.view (c.reuse s k x y f)) k z) :
    Update (c.view s) (c.view (c.reuse s k x y f)) k c.roots.toFinset
      E s.dummy (c.reuse s k x y f).dummy (cut (f.inside s) (s.bud f.left)) := by
  refine ⟨register_change reg ord en ?_ (fun z hz _ => grant z hz) (fun _ _ _ => rfl),
    ?_,Subset.rfl,fun _ h n => (n h).elim,?_⟩
  · intro z hz
    have miss : z ∉ s.batch c f := State.old_batch hz
    simp [height,reuse,State.join,State.install,miss]
  · refine Whole.of_mask (f.inside s) (s.tip f.left,s.bud f.left)
      (fun _ => State.in_cut) ?_
      (fun e he => ⟨links.uniform on he,shared.real _ he⟩)
      shared.named shared.tip_in shared.tip_ne ?_
    · exact fun z hz =>
        (on.missed (Bool.eq_false_iff.mp (links.roots z (List.mem_toFinset.mp hz)))).1
    · exact fun q hq ne => ⟨f.whole s (links.dummy _ hq),shared.unique _ hq ne⟩
  · have untouched (z) (b : (c.view s).Blank z) :
        (c.view (c.reuse s k x y f)).Blank z ∧ z ∉ cut (f.inside s) (s.bud f.left) := by
      have nk : s.known z ≠ true := b.1
      have nl : s.labeled z ≠ true := b.2
      obtain ⟨out,absent⟩ := on.missed nk
      simp [Blank,view,tree,reuse,State.join,State.install,nk,nl,
        State.batch_mem,absent,State.in_cut,out]
    exact fun _ _ a b => .inl ⟨(untouched _ a).1,untouched _ b⟩

end UMP.HI.Config
