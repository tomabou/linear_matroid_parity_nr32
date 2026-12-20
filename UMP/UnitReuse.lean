import UMP.UnitShrink

/-! # Reusing the inherited block name, with no numerical pivot -/

namespace UMP.UnitSearch
open HI HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {p : Desk V} {s : State V F} {c : Config V}
    {f : Fork V} {x y : V} {k a r : ℕ}

namespace Join

theorem reuse (h : Join c s k x y f) (rd : Fits p c s) (lim : k ≤ r)
    (cap : Fintype.card V ≤ 2^a) (diff : f.left ≠ f.right) :
    let act := shrink c (Fintype.card V) p k x y
    Correct p c s (c.reuse s k x y f) k r a act ∧ act.pivot = none := by
  have forest := h.ok.2.2.1
  have tr := forest.tracked
  have entry := forest.walks.entry forest.simple tr.dormant tr.names h.found
  have v := tr.names.inherit_of_entry tr.exits tr.dormant forest.simple h.found diff
    h.route.known entry
  have reg := v.register c k x y
  let t := c.reuse s k x y f
  let b := s.bud f.left
  let l := s.batch c f
  let q := (p.install l (paths p c x y (traceArms s f))).record b k
  let gs := (traceArms s f).groups s.block
  have change : Front q.born t ∧ Change s t k := by
    apply rd.front.register reg (fun _ h => h)
    obtain ⟨z,m⟩ := List.exists_mem_of_length_pos h.fresh
    obtain ⟨mem,un⟩ := mem_waiting.mp m
    exact ⟨z,State.in_cut.mpr ⟨f.contains s mem,fun eq => v.skip (eq ▸ mem)⟩,un⟩
  have fields : Fields q c t :=
    h.fields rd rd.toFields (.same h.route) (.same _ _ _) b _ _ none
  have par : Pred q t := by
    intro z mz
    apply rd.pred
    exact mz.imp_right fun a => (Bool.or_eq_false_iff.mp a).1
  have carried : Carried s t l := by
    apply carry (a := s.live l) (lev := fun z => Path.level c.real (s.armsPath f x y z))
      rfl (fun _ m => (List.mem_filter.mp m).1)
    · intro z kz lz miss
      change (s.labeled z || l.contains z) = true at lz
      exact .root z kz (by simpa [miss] using lz)
    · intro z pz
      exact .via z ⟨pz.1,(Bool.or_eq_false_iff.mp pz.2).1⟩
  have st : Stamps q.age t := by
    apply carried.copy (p := p) h.loc State.batch_nodup rfl _ rd.clock
    · exact fun _ m => (State.install_old (c := c) (paths := s.armsPath f x y)
        (ret := none) m).2
    · exact fun _ m => (State.install_new (c := c) (paths := s.armsPath f x y)
        (ret := none) m).2.2
    · change number p.age p.time l = _
      rw [rd.time]
  have mask := h.joint.groups forest h.ok.2.2.2 h.ok.1.2.2.fixed
  have all := fuse_eq (q := q) rd.names reg (v.same.trans v.name) mask
  have spec := bind fields par st rd.good change.1 all
  have rise := h.rise (EntryOrder.same _ _ _) reg.keep (fun z m => by
    change (s.labeled z || (s.batch c f).contains z) = true
    simp [m])
  have count : gs.length ≤ (waiting s f.arms).length + 3 := by
    have e : (traceArms s f).left ≠ (traceArms s f).right := diff
    rw [show gs = s.block f.left :: (traceArms s f).arr from ite_eq_right e,traceArr,
      List.length_cons]
    omega
  obtain ⟨eq,le⟩ := h.ascertain rd
  dsimp only
  rw [eq,shrinkAt,ite_eq_right (show (traceArms s f).left ≠ (traceArms s f).right from diff),
    rd.names,show (traceArms s f).left = f.left from rfl,v.name]
  exact ⟨h.assemble_spec rd lim cap rd.toFields rfl (.same _ _ _) rise change.2 b gs count
    none le spec,rfl⟩

end Join
end UMP.UnitSearch
