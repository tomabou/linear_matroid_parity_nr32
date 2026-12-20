import UMP.HIPathProofSkip

/-! # Consecutive pairs in the returned path avoid dummy diagonals -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u v w g : V} {f : Fork V}
  {d : Step2 V} {A : V → V → F}

theorem Untied.insert (a : Untied s) (q : Tied s) (ent : Entry s) (p : Forest s)
    (loc : c.Local s) (sp : c.Space s) (r : c.Route s x y f)
    (found : s.fork x y = some f) (high : c.model.vl s h i = some x)
    (ly : s.labeled y = true) (diff : s.block x ≠ s.block y)
    (m : c.NewArm s f g) : Untied (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let w := s.pivot d
  have lx : s.labeled x = true := (loc.ord.slots _ _ _ high).1
  have wt : Wired (maskPath w) := a.pivot q p loc sp r found lx ly m
  have e := clean_old (m.splice.fresh x lx) (q.separated diff)
  apply wt.install (c := c) (f := f) (x := x) (y := y)
    (by simp [maskPath,w,State.pivot,lx]) (by simp [maskPath,w,State.pivot,ly]) e (some (d.g,d.bud))
  intro z hz
  change z ∈ w.batch c f at hz
  change OpenRoute (maskPath w).A (HI.suffix (w.path (chosen f x y z)) z) (chosen f x y z)
  obtain ⟨arm,fr⟩ := State.batch_mem.mp hz
  have n : arrivals s f z := ⟨arm,(Bool.or_eq_false_iff.mp fr).1⟩
  have l : s.labeled (chosen f x y z) = true := by unfold chosen; split <;> assumption
  rw [m.tail sp r n l]
  exact (a.suffix ent loc.toCore p.simple r n l).mono fun u hu _ _ =>
    clean_old (loc.fresh sp l (tail_sub hu))

theorem Untied.step (a : Untied s) (q : Tied s) (pre : c.BeforeStep (F := F) c.ChartSource)
    (step : c.model.Mutation c.ChartSource s k t) : Untied t := by
  have good := step.ready.good
  have ent : Entry s := good.1.1.entry
  have p := good.2.2.1
  have loc := pre.table s ⟨good,p.tracked.table⟩
  have sp := pre.space s good
  cases step with
  | grow _ _ _ slot inp un edge =>
    exact a.discover q loc sp (loc.virgin inp un).1 (loc.ord.slots _ _ _ slot).1 edge
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    have lx : s.labeled x = true := (loc.ord.slots _ _ _ high).1
    have ly : s.labeled y = true := (loc.ord.slots _ _ _ low).1
    have diff : s.block x ≠ s.block y := bne_iff_ne.mp sep
    change Untied (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      exact a.insert q ent p loc sp r found high ly diff m
    · rw [reuse_eq eq found]
      apply Wired.install (s := maskPath s) (c := c) (f := f) (x := x) (y := y) a lx ly (q.separated diff) none
      intro z hz
      exact a.suffix ent loc.toCore p.simple r (State.batch_mem.mp hz)
        (by unfold chosen; split <;> assumption)

theorem Untied.trace (bank : c.Bank) {m : ℕ}
    (tr : c.Changes c.ChartSource (c.start A) m s) : Untied s ∧ Tied s := by
  induction tr with
  | refl => exact ⟨Wired.start c (maskPath (c.start A)).A,by simp [Tied,Config.start]⟩
  | next _ step ih => exact ⟨ih.1.step ih.2 bank.beforeChart step,ih.2.step bank.beforeChart step⟩

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_avoid (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    Coupled (maskPath t).A (t.path x ++ (t.path y).reverse) := by
  obtain ⟨_,tr⟩ := (hit_data hs bound hit).1.1.2.2.2
  have a := (Untied.trace (setup_bank bound) tr).1
  have d := outer_data hs bound hit
  have last (v) (lv : t.labeled v = true) : v ∈ t.path v := by
    obtain ⟨q,h⟩ := d.forest.walks.ends v lv
    rw [h]; simp
  have ne : y ∉ t.path x := fun m => d.diff _ m (last _ d.ly)
  have e : Adj (maskPath t).A x y := by
    exact clean_iff.mpr ⟨fun h => ne ((hit_dummy_path hs bound hit d.lx h).2.mp (last _ d.lx)),
      fun h => ne ((hit_dummy_path hs bound hit d.lx h).2.mpr (last _ d.lx))⟩
  exact (a x d.lx).close (a y d.ly) e

end UMP.HI.Reverse
