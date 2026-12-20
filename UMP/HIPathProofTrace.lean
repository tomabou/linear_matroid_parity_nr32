import UMP.HIPathProofPivot

/-! # Pairing of the complete alternating path returned by a search -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u v w g : V} {f : Fork V}
  {d : Step2 V} {A : V → V → F}

theorem Wired.insert (a : Wired s) (ent : Entry s) (p : Forest s)
    (loc : c.Local s) (sp : c.Space s) (r : c.Route s x y f)
    (found : s.fork x y = some f) (high : c.model.vl s h i = some x)
    (ly : s.labeled y = true) (edge : c.model.edge s x y = true)
    (m : c.NewArm s f g) : Wired (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let w := s.pivot d
  have lx : s.labeled x = true := (loc.ord.slots _ _ _ high).1
  have wt : Wired w := a.pivot ent p loc sp r found lx ly m
  have valid := m.valid loc.toCore sp
  have keep (u v : V) (hu : d.inside u = true) (hv : d.inside v = true)
      (e : Adj s.A u v) : Adj w.A u v := by
    by_contra gone
    rcases Step2.removed e gone valid with h|h
    · exact Bool.noConfusion (h.2.1.symm.trans hv)
    · exact Bool.noConfusion (h.2.1.symm.trans hu)
  have left := m.inside r.left
  have right := m.inside (f.contains s (List.mem_append_right _ (m.low loc.toCore r high edge)))
  have e := keep x y left right (edge_iff.mp edge)
  apply wt.install (c := c) (f := f) (by simp [w,State.pivot,lx]) (by simp [w,State.pivot,ly])
    e (some (d.g,d.bud))
  intro z hz
  obtain ⟨arm,fr⟩ := State.batch_mem.mp hz
  have n : arrivals s f z := ⟨arm,(Bool.or_eq_false_iff.mp fr).1⟩
  have l : s.labeled (chosen f x y z) = true := by unfold chosen; split <;> assumption
  have sub := old_tail found (p.simple _ lx) (p.simple _ ly) arm
  rw [m.tail sp r n l]
  exact (a.suffix ent loc.toCore p.simple r n l).mono fun u hu v hv =>
    keep u v (m.inside (f.contains s (sub hu))) (m.inside (f.contains s (sub hv)))

theorem Wired.step (a : Wired s) (pre : c.BeforeStep (F := F) c.ChartSource)
    (step : c.model.Mutation c.ChartSource s k t) : Wired t := by
  have good := step.ready.good
  have ent : Entry s := good.1.1.entry
  have p := good.2.2.1
  have loc := pre.table s ⟨good,p.tracked.table⟩
  have sp := pre.space s good
  cases step with
  | grow _ _ _ slot inp un edge =>
    exact a.discover loc sp (loc.virgin inp un).1 (loc.ord.slots _ _ _ slot).1 edge
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    have lx : s.labeled x = true := (loc.ord.slots _ _ _ high).1
    have ly : s.labeled y = true := (loc.ord.slots _ _ _ low).1
    change Wired (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      exact a.insert ent p loc sp r found high ly edge m
    · rw [reuse_eq eq found]
      apply a.install (c := c) (f := f) lx ly (edge_iff.mp edge) none
      intro z hz
      exact a.suffix ent loc.toCore p.simple r (State.batch_mem.mp hz)
        (by unfold chosen; split <;> assumption)

theorem Wired.trace (bank : c.Bank) {m : ℕ}
    (tr : c.Changes c.ChartSource (c.start A) m s) : Wired s := by
  induction tr with
  | refl => exact Wired.start _ _
  | next _ step ih => exact Wired.step ih bank.beforeChart step

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_coupled (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    Coupled t.A (t.path x ++ (t.path y).reverse) := by
  obtain ⟨_,tr⟩ := (hit_data hs bound hit).1.1.2.2.2
  have wired := Wired.trace (setup_bank bound) tr
  have d := outer_data hs bound hit
  exact (wired x d.lx).close (wired y d.ly) d.edge

end UMP.HI.Reverse
