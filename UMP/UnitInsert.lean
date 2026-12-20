import UMP.UnitReuse

/-! # The inserting branch of a guarded blossom -/

namespace UMP.UnitSearch
open HI HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {p : Desk V} {s : State V F} {c : Config V}
    {f : Fork V} {x y u : V} {k a r : ℕ}

namespace Join

theorem newTip (h : Join c s k x y f) (quiet : s.Quiet) (m : c.NewArm s f u) :
    NewTip c s (c.insertArm s k x y f (c.step s f u)) k (c.step s f u) := by
  have sp := h.bank.beforeChart.space _ h.ok
  let d := c.step s f u
  have v := m.valid h.loc.toCore sp
  refine ⟨m.pivot_data h.loc sp h.route quiet,?_,?_,sp.spare _⟩
  · obtain ⟨parent,_,miss⟩ := h.loc.ord.child m.branch v.old_g v.gone v.arc.symm
    change s.parent u = f.left at parent
    change Seen s f.left
    rw [← parent]
    exact .via _ ⟨h.route.known _ (f.contains _ (List.mem_append_left _
      (List.mem_of_mem_head? m.first))),Bool.eq_false_iff.mpr miss⟩
  · intro z hit
    change (s.known z || z == d.bud || z == d.tip) = true
    change (f.inside s z || z == d.bud || z == d.tip) = true at hit
    exact (Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp hit).imp_left fun a =>
      Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp a).imp_left (h.route.known z))))

theorem inserted (h : Join c s k x y f) (rd : Fits p c s) (lim : k ≤ r)
    (cap : Fintype.card V ≤ 2^a) (quiet : s.Quiet) (m : c.NewArm s f u) :
    let d := c.step s f u
    let act := shrink c (Fintype.card V) p k x y
    Correct p c s (c.insertArm s k x y f d) k r a act ∧
      act.pivot = some (d,f.low.head?.getD u) := by
  let d := c.step s f u
  let w := s.pivot d
  let t := c.insertArm s k x y f d
  let l := w.batch c f
  let q := ((p.pivot d).install l (paths p c x y (traceArms s f))).record d.bud k
  let gs := d.bud :: d.tip :: (traceArms s f).groups s.block
  have new := h.newTip quiet m
  have reg := new.data.register
  have sp := h.bank.beforeChart.space _ h.ok
  have forest := h.ok.2.2.1
  have order := EntryOrder.pivot h.ok h.bank h.route m
  have mid := rd.toFields.pivot m.splice forest.walks
  have fields : Fields q c t :=
    h.fields rd mid (.pivot h.ok h.bank h.route m h.lx h.ly) order d.bud d.tip
      d.inside (some (d.g,d.bud))
  have par : Pred q t := by
    apply new.pred rd.pred
    · exact Function.update_self _ _ _
    · intro z off
      have ne : z ≠ d.bud := fun e => Bool.noConfusion (off.symm.trans
        (e.symm ▸ new.data.valid.b))
      exact Function.update_of_ne ne _ _
  have carried : Carried s t l := by
    apply new.carry (a := w.live l) (lev := fun z => Path.level c.real (w.armsPath f x y z))
      rfl (fun _ m => (List.mem_filter.mp m).1)
    intro z lz miss
    change (s.labeled z || z == d.tip || l.contains z) = true at lz
    simpa [miss] using lz
  have stamps : Stamps q.age t := by
    apply carried.shift (p := p) h.loc.toCore new.data.extension State.batch_nodup rfl _ rd.clock
    · exact fun _ m => (State.install_new (c := c) (paths := w.armsPath f x y)
        (ret := some (d.g,d.bud)) m).2.2
    · change number p.age (p.time+1) l = _
      rw [rd.time]
  obtain ⟨clock,change⟩ := new.front rd.front
  have mask : ∀ z, (∃ a ∈ gs, s.block z = s.block a) ↔ d.inside z = true := by
    intro z
    have fb : s.known d.bud = false := sp.free _
    have ft : s.known d.tip = false := sp.free _
    have touching := h.joint.groups forest h.ok.2.2.2 h.ok.1.2.2.fixed z
    change _ ↔ (f.inside s z || z == d.bud || z == d.tip) = true
    simp only [gs,List.mem_cons,or_and_right,exists_or,exists_eq_left,h.loc.fixed _ fb,
      h.loc.fixed _ ft,h.loc.single_name fb,h.loc.single_name ft,touching,Bool.or_eq_true,beq_iff_eq]
    tauto
  have names := fuse_eq (q := q) rd.names reg (h.loc.fixed _ (sp.free _)) mask
  have spec := bind fields par stamps rd.good clock names
  have rise := h.rise order reg.keep (fun z m => by
    change (w.labeled z || (w.batch c f).contains z) = true
    change z ∈ w.batch c f at m
    simp [m])
  have count : gs.length ≤ (waiting s f.arms).length + 3 := by
    simp only [gs,List.length_cons,Arms.groups,traceArr]
    split <;> simp
  obtain ⟨eq,le⟩ := h.ascertain rd
  have high : (traceArms s f).high.head? = some u :=
    (h.joint.left.first forest.walks h.ok.2.2.2).trans m.first
  have low : (traceArms s f).low.head? = f.low.head? := h.joint.right.first forest.walks h.ok.2.2.2
  have marks := h.joint.mask forest.walks h.ok.2.2.2 h.ok.1.2.2.fixed
  dsimp only
  rw [eq,shrinkAt,ite_eq_left (show (traceArms s f).left = (traceArms s f).right from m.same),
    high]
  dsimp only
  rw [rd.names,marks,rd.make,low]
  exact ⟨h.assemble_spec rd lim cap mid rfl order rise change d.bud gs count _
    le spec,rfl⟩

end Join
end UMP.UnitSearch
