import UMP.HIDirtyBranch

/-! # Terminal exit geometry from the actual HI history -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u v w g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

theorem Ascent.step (a : c.Ascent s) (pre : c.BeforeStep (F := F) c.ChartSource)
    (step : c.model.Mutation c.ChartSource s k t) (data : c.StageData s) :
    c.Ascent t := by
  have good := step.ready.good
  have p := good.2.2.1
  have loc := pre.table s ⟨good,p.tracked.table⟩
  have sp := pre.space _ good
  obtain ⟨order,quiet,m,stage,facts,age⟩ := data
  have bound := (pre.first step p good.1.1.places order facts.active
    (fun _ h => (age _ h).trans (stage.le step))).1
  cases step with
  | @grow i j u y scan _ _ slot inp un edge =>
    obtain ⟨line,_,_,ry,rm⟩ := loc.virgin inp un
    obtain ⟨lab,lev⟩ := loc.ord.slots _ _ _ slot
    cases flag : c.model.edge s u ((c.model (F := F)).mate y) with
    | false => exact a.plain (k := k) loc line lab ry rm
    | true =>
      rw [flag] at bound
      exact a.instant loc sp line lab lev ry rm (edge_iff.mp edge) (edge_iff.mp flag) bound
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    change c.ParentStage (c.merge s k x y) k at bound
    change c.Ascent (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found] at bound ⊢
      exact a.insert loc sp r m kh hh high low edge bound quiet
    · rw [reuse_eq eq found] at bound ⊢
      exact a.reuse loc r kh hh high low edge bound

theorem StageData.ascent (init : c.StageData (c.start A)) (bank : c.Bank) {m : ℕ}
    (tr : c.Changes c.ChartSource (c.start A) m s) : c.Ascent s := by
  induction tr with
  | refl => intro z hz; contradiction
  | next p step ih => exact Ascent.step ih bank.beforeChart step (init.trace bank p)

structure OuterHit (c : Config V) (s : State V F) (k : ℕ) (x y : V) : Prop where
  forest : Forest s
  orig : Origins s
  core : c.Core s
  order : c.BlockOrder s
  asc : c.Ascent s
  entry : Entry s
  active : s.Available
  diff : ∀ u ∈ s.path x, u ∉ s.path y
  lx : s.labeled x = true
  ly : s.labeled y = true
  edge : Adj s.A x y
  high : k < c.height s x
  low : c.height s y ≤ k
  sum : c.height s x + c.height s y = 2*k+1
  least : c.model.Bound s k

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem outer_data (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    (setup s (Blocks.active A s) N).OuterHit t j x y := by
  let c := setup s (Blocks.active A s) N
  have a := (metered_input hs bound k).2.2.2.2.2
  rw [hit] at a
  change c.model.Hit (c.Context (c.History (chartAt A s N))) t j x y at a
  obtain ⟨ctx,_,edge,_,diff,h,i,q,l,xs,ys,_,_,small,big,sum,least⟩ := a
  obtain ⟨_,tr⟩ := ctx.1.2.2.2
  have bank : c.Bank := setup_bank bound
  have start : c.Seed (chartAt A s N) := seed (Blocks.table A s)
  have support : ∀ u v, Adj (chartAt A s N) u v → u ∈ c.roots ∨ u ∈ c.input := by
    obtain ⟨d,_⟩ := Certified.table_spec hs
    rw [chartAt_eq d]
    exact support_padded d
  obtain ⟨_,_,_,_,facts,_⟩ := (start.stage support).trace bank tr
  have core := history_core _ ctx
  obtain ⟨forest,orig⟩ := ctx.2.2
  obtain ⟨lx,ex⟩ := core.ord.slots _ _ _ xs
  obtain ⟨ly,ey⟩ := core.ord.slots _ _ _ ys
  have heads : (t.path x).head? ≠ (t.path y).head? := by simpa [model,interface] using diff
  exact ⟨forest,orig,core,ctx.1.2.2.1,(start.stage support).ascent bank tr,
    ctx.1.1.entry,facts.active,(forest.walks.path _ lx).different
      (forest.walks.path _ ly) (forest.simple _ ly) core orig heads,lx,ly,edge_iff.mp edge,
    big.trans_eq ex.symm,ey.trans_le small,(congrArg₂ Nat.add ex ey).trans sum,
    fun _ _ _ _ e => sum.ge.trans (least _ _ _ _ e)⟩

end UMP.HI.Reverse
