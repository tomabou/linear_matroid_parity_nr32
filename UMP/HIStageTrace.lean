import UMP.HIStageGrow

/-! # Simultaneous induction on the guarded trace -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

theorem BeforeStep.first (pre : c.BeforeStep P) (step : c.model.Mutation P s k t)
    (p : Forest s) (locs : c.Locations s) (o : SlotOrder s) (active : s.Available)
    (age : c.ParentStage s k) : c.ParentStage t k ∧ c.FirstOrder t := by
  have loc := pre.table s ⟨step.ready.good,p.tracked.table⟩
  have sp := pre.space _ step.ready.good
  have tab := pre.maintain step p.tracked.table
  have places := pre.locations step p locs
  cases step with
  | @grow i j u y scan _ _ slot inp un edge =>
    obtain ⟨line,_,_,ry,rm⟩ := loc.virgin inp un
    obtain ⟨lab,lev⟩ := loc.ord.slots _ _ _ slot
    have front := o.first loc active scan slot inp un
    cases flag : c.model.edge s u ((c.model (F := F)).mate y) with
    | false =>
      rw [flag] at tab places
      exact age.plain loc line front lab lev ry rm tab places
    | true =>
      rw [flag] at tab places
      exact age.instant loc sp line front lab lev ry rm (edge_iff.mp edge) (edge_iff.mp flag) tab places
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    change Maintained (c.merge s k x y) at tab
    change c.Locations (c.merge s k x y) at places
    change c.ParentStage (c.merge s k x y) k ∧ c.FirstOrder (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found] at tab places ⊢
      exact age.insert loc sp r m kh hh high low edge tab places
    · rw [reuse_eq eq found] at tab places ⊢
      exact age.reuse loc r kh hh high low edge tab places

/-- The index is the last mutation round, which may precede the next scan. -/
def StageData (c : Config V) (s : State V F) :=
  SlotOrder s ∧ s.Quiet ∧ ∃ j, c.StageBounds s j ∧ c.Facts j s ∧ c.ParentStage s j

theorem Seed.stage (a : c.Seed A) (support : ∀ x y, Adj A x y → x ∈ c.roots ∨ x ∈ c.input) :
    c.StageData (c.start A) := by
  refine ⟨.start a.nd _,quiet_start _ _,0,⟨?_,fun _ _ _ _ => Nat.zero_le _⟩,
    ⟨input_start support,age_start _,.start _ _,.start _ _⟩,fun _ hz => by contradiction⟩
  rintro p i q j ⟨_,x,y,hx,hy,edge,_⟩
  have lx := (a.table.ord.slots _ _ _ hx).1
  have ly := (a.table.ord.slots _ _ _ hy).1
  have bx := a.rows x (by simpa [tree,Config.start] using lx)
  have by' := a.rows y (by simpa [tree,Config.start] using ly)
  exact (a.bi.flip (x := x) (y := y) (edge_iff.mp edge) (bx.trans by'.symm)).elim

theorem StageData.next (a : c.StageData s) (pre : c.BeforeStep P)
    (step : c.model.Mutation P s k t) (p : Forest s) (locs : c.Locations s) :
    c.StageData t ∧ c.FirstOrder t := by
  obtain ⟨o,q,j,b,facts,age⟩ := a
  have le := b.le step
  have now : c.Facts k s := ⟨facts.support,fun _ h => (facts.age _ h).trans le,
    facts.blocks,facts.active⟩
  obtain ⟨new,first⟩ := pre.first step p locs o facts.active (fun _ h => (age _ h).trans le)
  obtain ⟨facts',q'⟩ := pre.frame step p q now
  exact ⟨⟨pre.slotOrder step p locs o,q',k,pre.stage step,facts',new⟩,first⟩

end UMP.HI.Config
