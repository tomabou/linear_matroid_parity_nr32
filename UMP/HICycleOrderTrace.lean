import UMP.HICycleOrderTips

/-! # Tip paths along the actual search, including ordinary and immediate insertion -/

namespace UMP.HI.Config
open Finset
variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F] [Fintype V]
    {c : Config V} {s : State V F} {k : ℕ} {x y z u v w : V}


variable {f : Fork V} {t : State V F} {i g h : ℕ}

theorem TipPaths.insert (a : TipPaths s) (p : Forest s)
    (loc : c.Local s) (sp : c.Space s) (r : c.Route s x y f) {g : V}
    (m : c.NewArm s f g) (high : c.model.vl s h i = some x)
    (ly : s.labeled y = true) (e : c.model.edge s x y = true) :
    TipPaths (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let w := s.pivot d
  let t := c.insertArm s k x y f d
  have reg : s.Register t k d.inside d.bud := m.register loc sp r
  have stay (z) (hz : s.labeled z = true) : t.path z = s.liftPath d z := by
    have lab : w.labeled z = true := by simp [w,State.pivot,hz]
    change (if z ∈ w.batch c f then _ else w.path z) = w.path z
    rw [ite_eq_right (State.old_batch lab)]
  apply a.pivot m.splice (m.valid loc.toCore sp) reg rfl rfl stay
  intro z ins b ne
  cases l : s.labeled z with
  | true =>
    rw [stay _ l]
    exact lift_tip ins (p.walks.last l)
  | false =>
    have old : d.old z := ⟨b,ne⟩
    have n := m.entry z ((make_old old).symm.trans ins) l
    change z ≠ d.tip at ne
    have un : w.labeled z = false := by simp [w,State.pivot,l,ne]
    have mem : z ∈ w.batch c f := State.batch_mem.mpr ⟨n,un⟩
    have top : d.tip ∈ w.path x := lift_tip (m.inside r.left)
      (p.walks.last (loc.ord.slots _ _ _ high).1)
    have bot : d.tip ∈ w.path y := lift_tip (m.inside (f.contains s
      (List.mem_append_right _ (m.low loc.toCore r high e)))) (p.walks.last ly)
    change d.tip ∈ if z ∈ w.batch c f then w.armsPath f x y z else w.path z
    rw [ite_eq_left mem,State.armsPath]
    split <;> exact List.mem_append_left _ (List.mem_append_left _ (by assumption))

theorem TipPaths.step (a : TipPaths s) (pre : c.BeforeStep (F := F) c.ChartSource)
    (step : c.model.Mutation c.ChartSource s k t) : TipPaths t := by
  have good := step.ready.good
  have p := good.2.2.1
  have loc := pre.table s ⟨good,p.tracked.table⟩
  have sp := pre.space s good
  cases step with
  | @grow i j u y _ _ _ slot inp un edge =>
    obtain ⟨line,_,side,_⟩ := loc.virgin inp un
    have lab : s.labeled u = true := (loc.ord.slots _ _ _ slot).1
    change TipPaths (c.discover s k u y (c.model.edge s u (c.mate y)))
    cases flag : c.model.edge s u (c.mate y) with
    | false =>
      change TipPaths (c.plain s u y)
      apply a.same (t := c.plain s u y) rfl rfl ((loc.line line side).preserve u)
      intro z hz
      obtain ⟨d,n⟩ := line.away (.inl hz)
      simp [plain,lower,prepare,hz,n]
    | true =>
      let d := c.make s u y (c.pair y)
      have v : c.PivotData s (c.instant s k u y d) k d :=
        immediate_data loc sp line rfl lab (edge_iff.mp edge) (edge_iff.mp flag)
      apply a.pivot v.extension.toSplice v.valid v.register v.matrix rfl
      · intro z hz
        obtain ⟨f,n⟩ := line.away (.inl hz)
        simp [instant,State.join,lower,State.pivot,prepare,n,f,State.liftPath]
      · intro z ins b ne
        have o : d.old z := ⟨b,ne⟩
        have ph : c.pair y z = true := (make_old (c := c) (s := s) (u := u) (y := y) (mask := c.pair y) o).symm.trans ins
        have pairZ : z = y ∨ z = c.mate y := by simpa [pair] using ph
        rcases pairZ with h|h <;> rw [h] <;>
          simp [instant,State.join,lower]
        split <;> simp
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    have ly : s.labeled y = true := (loc.ord.slots _ _ _ low).1
    change TipPaths (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      exact a.insert p loc sp r m high ly edge
    · rw [reuse_eq eq found]
      apply a.same (t := c.reuse s k x y f) rfl rfl
      · intro u v e
        simp only [Config.reuse,State.join,State.install]
        rw [f.whole s e,e]
      · intro z hz
        have n : z ∉ s.batch c f := State.old_batch hz
        simp [Config.reuse,State.join,State.install,n,hz]

theorem TipPaths.trace (bank : c.Bank) {A : V → V → F} {m : ℕ}
    (tr : c.Changes c.ChartSource (c.start A) m s) : TipPaths s := by
  induction tr with
  | refl => simp [TipPaths,Config.start]
  | next _ step ih => exact ih.step bank.beforeChart step

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset Frozen
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_tipPaths (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) : TipPaths t := by
  obtain ⟨_,tr⟩ := (hit_data hs bound hit).1.1.2.2.2
  exact TipPaths.trace (setup_bank bound) tr

end UMP.HI.Reverse
