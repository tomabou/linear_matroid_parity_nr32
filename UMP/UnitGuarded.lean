import UMP.UnitWire

/-! # Guarded transitions on the reference journal and the scalar machine -/

namespace UMP.UnitSearch.Scope
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.Meter HI.Model

variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {D : Scope V F} {m : Memory V F} {z z' : Ref V F} {x y : V} {k i j h : ℕ}

def ref (D : Scope V F) := (hooks (F := F) D.c).attach

theorem lower_prev (z : Ref V F) (b : D.before (D.ref.growOne k i j z).state) :
    D.before z := by
  unfold growOne at b
  split at b
  · next u v hu hv =>
    split at b
    · let flag := D.ref.edge z u (D.ref.mate v)
      have a := Online.grow_cases D.c (z,([],[]),0,0) k u v flag
      exact ⟨a.before b.1,(D.c.appendOnly (F := F)).discover z.1.1 k u v flag |>.trans b.2⟩
    · exact b
  · exact b

theorem upper_prev (z : Ref V F) (b : D.before (D.ref.inspectOne k h i j z).state) :
    D.before z := by
  unfold inspectOne at b
  split at b
  · next u v hu hv =>
    split at b
    · split at b
      · have a := Online.join_cases D.c (z,([],[]),0,0) k u v
        exact ⟨a.before b.1,((D.c.appendOnly (F := F)).merge z.1.1 k u v).trans b.2⟩
      · exact b
    · exact b
  · exact b

structure Effect (D : Scope V F) (m : Memory V F) (z z' : Ref V F) (k : ℕ)
    (w : Act V) : Prop where
  proper : Correct m.desk D.c z.1.1 z'.1.1 k D.r D.a w
  quiet : z'.1.1.Quiet
  journal : z' = add z z'.1.1 w.pivot
  num : z'.1.1.A = matrix z.1.1.A w.pivot

theorem Effect.perform {w : Act V} (p : Effect D m z z' k w)
    (rd : D.Match k m z) (ok : D.Valid) (after : D.before z') :
    ∃ m', applyAct m w = (.done m',(applyAct m w).2) ∧ D.Match k m' z' ∧
      (applyAct m w).2 + D.funds m z ≤ D.funds m' z' + 400 := by
  obtain ⟨a,b,e,r⟩ := rd.apply ok w p.num p.quiet p.proper (p.journal ▸ after)
  rw [← p.journal] at e r
  exact ⟨a,b,e,r⟩

theorem lower_effect (ok : D.Valid) (lim : k ≤ D.r) (rd : D.Match k m z)
    (q : UnitSearch.Growing D.c z.1.1 k x y) :
    let flag := D.c.model.edge z.1.1 x (D.c.mate y)
    Effect D m z (D.ref.discover z k x y flag) k (grow D.c m.desk k x y flag) := by
  dsimp only
  cases e : D.c.model.edge z.1.1 x (D.c.mate y) with
  | false => exact ⟨grow_plain rd.fit ok.bank q lim _,quiet_discover (k := k) rd.quiet false,rfl,rfl⟩
  | true =>
    obtain ⟨_,mem⟩ := q.input
    have ne := ok.ne y (List.mem_of_getElem? mem)
    refine ⟨grow_instant rd.fit ok.bank q e ne lim _,quiet_discover (k := k) rd.quiet true,?_,?_⟩
    · dsimp only [grow,ite_true]; rw [rd.fit.make]; rfl
    · dsimp only [grow,ite_true]; rw [rd.fit.make]; rfl

theorem upper_effect (ok : D.Valid) (lim : k ≤ D.r) (rd : D.Match k m z)
    (g : D.c.MergeScan z.1.1 k x y) :
    Effect D m z (D.ref.merge z k x y) k (shrink D.c D.layout.width m.desk k x y) := by
  obtain ⟨_,_,_,stage,kh,hh,hi,hj,hu,hv,edge,sep,same⟩ := g
  obtain ⟨f,found,r,branch⟩ := (ok.bank.beforeChart.shape stage kh hh hi hj hu hv edge sep same).found
  have a : Join D.c z.1.1 k x y f :=
    ⟨ok.bank,⟨_,_,_,stage,kh,hh,hi,hj,hu,hv,edge,sep,same⟩,found⟩
  have q : (D.c.merge z.1.1 k x y).Quiet := quiet_merge rd.quiet
  by_cases e : f.left = f.right
  · obtain ⟨u,p⟩ := branch e
    obtain ⟨good,act⟩ := a.inserted rd.fit lim ok.cap rd.quiet p
    refine ⟨?_,q,?_,?_⟩
    · change Correct _ _ _ (D.c.merge z.1.1 k x y) _ _ _ _
      rw [p.merge found]
      exact good
    · simp only [ref,EventLog.attach,hooks,Recorder.actions,layout,act,found,ite_eq_left e,p.first]
      rfl
    · change (D.c.merge z.1.1 k x y).A = _
      rw [p.merge found,layout,act]
      rfl
  · obtain ⟨good,act⟩ := a.reuse rd.fit lim ok.cap e
    refine ⟨?_,q,?_,?_⟩
    · change Correct _ _ _ (D.c.merge z.1.1 k x y) _ _ _ _
      rw [reuse_eq e found]
      exact good
    · simp only [ref,EventLog.attach,hooks,Recorder.actions,layout,act,found,ite_eq_right e]
      rfl
    · change (D.c.merge z.1.1 k x y).A = _
      rw [reuse_eq e found,layout,act]
      rfl

end UMP.UnitSearch.Scope
