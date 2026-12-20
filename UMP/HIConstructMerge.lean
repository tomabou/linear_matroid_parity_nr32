import UMP.HIConstructArms

/-!
# Blossom with either a reused or a new dummy

In the insertion branch the triggering low endpoint cannot equal
the common ancestor. Otherwise the high endpoint would be an
unlabeled child by Claim 4.19, contradicting its live slot.
-/

namespace UMP.HI.Config

variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t w : State V F} {f : Fork V} {k h i j : ℕ} {x y z g : V}

abbrev step (c : Config V) (s : State V F) (f : Fork V) (g : V) :=
  c.make s f.left g (f.inside s)

structure NewArm (c : Config V) (s : State V F) (f : Fork V) (g : V) : Prop where
  same : f.left = f.right
  first : f.high.head? = some g
  splice : c.Splice s (c.step s f g)
  branch : c.model.Branch s (c.tree s) (c.step s f g)
  arc : Adj s.A f.left g
  entry : ∀ z, f.inside s z = true → s.labeled z = false → z ∈ f.arms
  out : f.inside s f.left = false

structure Raised (c : Config V) (s t w : State V F) (k h : ℕ)
    (x y : V) (f : Fork V) : Prop where
  read : c.model.Readout s t s.A c.base s.vl
  arms : c.model.Arms s t s.A s.vl c.base c.real (w.armsPath f x y)
    (c.tree s) (arrivals s f) (w.live (w.batch c f)) k h x y
  op : c.model.Numerical s t c.base s.A (arrivals s f) (c.tree s).via

theorem Core.reuse (a : c.Core s) (r : c.Route s x y f)
    (eq : s.block f.left = s.block f.right) (diff : f.left ≠ f.right)
    (high : c.model.vl s h i = some x) (low : c.model.vl s (2*k+1-h) j = some y) :
    c.Raised s (c.reuse s k x y f) s k h x y f := by
  obtain ⟨lx,px⟩ := a.ord.slots _ _ _ high
  obtain ⟨ly,py⟩ := a.ord.slots _ _ _ low
  refine ⟨a.readout ?_ ?_,?_,.stay a.bi (fun _ _ => rfl)⟩
  · intro z hz
    change s.known z = true ∨ (s.labeled z || _) = true
    exact hz.imp_right fun l => by rw [l]; rfl
  · intro u v e
    simp only [Config.reuse,State.join,State.install]
    rw [f.whole s e,e]
  · have joint : (c.reuse s k x y f).block x = (c.reuse s k x y f).block y := by
      simp [Config.reuse,State.join,r.left,r.right eq diff]
    exact r.arms a (px ▸ a.mass _ lx) (py ▸ a.mass _ ly)
      (fun _ l => l) (fun _ => r.before) joint rfl

theorem NewArm.valid (m : c.NewArm s f g) (a : c.Core s) (sp : c.Space s) :
    (c.step s f g).Valid c.base s.A := by
  have mem := List.mem_of_mem_head? (show g ∈ f.high.head? from m.first)
  exact a.valid sp m.splice.anchor m.arc m.out (f.contains s (List.mem_append_left _ mem))

theorem NewArm.inside (_m : c.NewArm s f g) {z : V} (inH : f.inside s z = true) :
    (c.step s f g).inside z = true := by
  simp [step,make,inH]

theorem NewArm.low (m : c.NewArm s f g) (a : c.Core s) (r : c.Route s x y f)
    (high : c.model.vl s h i = some x) (edge : c.model.edge s x y = true) :
    y ∈ f.low := by
  have lx := (a.ord.slots _ _ _ high).1
  rcases r.low with l|eq
  · exact l
  have ey : y = (c.step s f g).c := eq.trans m.same.symm
  have e : Adj s.A x y := edge_iff.mp edge
  exact ((a.ord.child m.branch (m.splice.fresh _ lx) (m.inside r.left)
    (ey ▸ e)).2.2 lx).elim

theorem Core.insert_read (a : c.Core s) (sp : c.Space s) (g : V) :
    c.model.Readout s (c.insertArm s k x y f (c.step s f g)) s.A c.base s.vl := by
  apply a.readout
  · intro z hz
    rcases hz with hz|hz <;> simp [insertArm,State.join,State.install,State.pivot,hz]
  · intro u v e
    have eq : (c.step s f g).inside u = (c.step s f g).inside v :=
      a.whole sp (fun _ _ h => f.whole s h) _ _ e
    simp only [insertArm,State.join,State.install,State.pivot]
    rw [eq,e]

theorem NewArm.numeric (m : c.NewArm s f g) (a : c.Core s) (sp : c.Space s)
    (r : c.Route s x y f) :
    c.model.Numerical s (c.insertArm s k x y f (c.step s f g)) c.base s.A
      (arrivals s f) (c.tree s).via := by
  let d := c.step s f g
  let pre := s.pivot d
  have v := m.valid a sp
  apply Model.Numerical.ordinary (t := c.insertArm s k x y f d) a.ord m.branch v (fun _ _ => edge_iff)
  · intro p b z hz
    change (s.vl.assign (pre.live (pre.batch c f)) c.real (pre.armsPath f x y)).read p b = _ at hz
    rcases VL.origin hz with prev|⟨_,mem,_⟩
    · exact m.splice.fresh _ (a.ord.slots _ _ _ prev).1
    · have hit := (State.batch_mem.mp (List.mem_filter.mp mem).1).1
      exact sp.old (.inr (r.known _ (f.contains s hit)))
  · intro z unseen
    change (!((s.known z || z == d.bud || z == d.tip)) && _) = true at unseen
    have a1 := (Bool.and_eq_true_iff.mp unseen).1
    simp at a1
    have oz : d.old z := ⟨a1.1.2,a1.2⟩
    rw [make_old oz]
    exact Bool.eq_false_iff.mpr fun h => Bool.noConfusion (a1.1.1.symm.trans (r.known _ h))
  · intro z oz inside un
    rw [make_old oz] at inside
    have nl : s.labeled z = false := Bool.eq_false_iff.mpr un
    exact ⟨m.entry _ inside nl,nl⟩

theorem NewArm.raised (m : c.NewArm s f g) (a : c.Core s) (sp : c.Space s)
    (r : c.Route s x y f) (high : c.model.vl s h i = some x)
    (low : c.model.vl s (2*k+1-h) j = some y) (hit : c.model.edge s x y = true) :
    c.Raised s (c.insertArm s k x y f (c.step s f g)) (s.pivot (c.step s f g)) k h x y f := by
  obtain ⟨lx,px⟩ := a.ord.slots _ _ _ high
  obtain ⟨ly,py⟩ := a.ord.slots _ _ _ low
  have ry := m.inside (f.contains s (List.mem_append_right _ (m.low a r high hit)))
  have joint : (c.insertArm s k x y f (c.step s f g)).block x =
      (c.insertArm s k x y f (c.step s f g)).block y := by
    simp [insertArm,State.join,ry,m.inside r.left]
  refine ⟨a.insert_read sp g,r.arms a (px ▸ a.pivot_mass m.splice lx)
    (py ▸ a.pivot_mass m.splice ly) ?_ ?_ joint rfl,m.numeric a sp r⟩
  · intro z l
    simp [State.pivot,l]
  · intro z nz
    apply r.after m.splice m.same rfl nz (sp.old (.inr (r.known _ (f.contains s nz.1))))
    unfold chosen
    split
    · exact lx
    · exact ly

end UMP.HI.Config
