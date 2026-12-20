import UMP.HIArmBirthClose

/-! # Locate the remaining obstruction in a guarded execution -/

namespace UMP.HI.Config
open Reverse
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {s t : State V F} {x y z : V} {c : Config V} {k m : ℕ}
    {A : V → V → F}

theorem fresh_short (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (step : c.model.Mutation c.ChartSource s k t) (fresh : s.known z = false)
    (un : s.labeled z = false) (lz : t.labeled z = true) (rz : t.retired z = false) :
    (∃ P a, t.labeled a = false ∧ t.path z = P ++ a :: t.frag z) ∧
      (t.frag z = [z] ∨ ∃ u v, t.frag z = [u,v,z]) := by
  have pre := bank.beforeChart (F := F)
  have good := step.ready.good
  have loc := pre.table s ⟨good,good.2.2.1.tracked.table⟩
  have sp := pre.space s good
  cases step with
  | @grow i j u v scan _ _ slot inp unseen hit =>
    have line := (loc.virgin inp unseen).1
    generalize eq : c.model.discover s k u v (c.model.edge s u ((c.model (F := F)).mate v)) = t at *
    change c.discover s k u v (c.model.edge s u (c.mate v)) = t at eq
    subst t
    have vn := ne _ (List.mem_of_getElem? inp)
    cases flag : c.model.edge s u (c.mate v) <;> rw [flag] at lz rz
    · have ez : z = c.mate v := by simpa [discover,lower,prepare,un] using lz
      subst z
      refine ⟨⟨s.path u,v,?_,?_⟩,.inl ?_⟩ <;>
        simp [discover,lower,prepare,vn.symm,(line.fresh _ (.inl rfl)).2]
    · let d := c.make s u v (c.pair v)
      let t := c.instant s k u v d
      have data : c.PivotData s t k d := immediate_data loc sp line rfl
        (loc.ord.slots _ _ _ slot).1 (edge_iff.mp hit) (edge_iff.mp flag)
      have oy := data.valid.old_of_adj (edge_iff.mp hit).symm
      have om := data.valid.old_of_adj (edge_iff.mp flag).symm
      have miss : z ≠ v := by
        change (s.retired z || z == v) = false at rz
        exact beq_eq_false_iff_ne.mp (Bool.or_eq_false_iff.mp rz).2
      change (s.labeled z || z == d.tip || z == c.mate v || (z == v && true)) = true at lz
      have cases' : z = d.tip ∨ z = c.mate v := by simpa [un,miss] using lz
      change (∃ P a, t.labeled a = false ∧ t.path z = P ++ a :: t.frag z) ∧
        (t.frag z = [z] ∨ ∃ i j, t.frag z = [i,j,z])
      rcases cases' with rfl|rfl
      · refine ⟨⟨s.path u,d.bud,data.register.bud.2,?_⟩,.inl ?_⟩ <;>
          simp [t,instant,State.join,lower,State.pivot,State.liftPath,prepare,om.2.symm,oy.2.symm,show d.c = u from rfl]
      · refine ⟨⟨s.path u,d.bud,data.register.bud.2,?_⟩,.inr ⟨d.tip,v,?_⟩⟩ <;>
          simp [t,instant,State.join,lower]
  | @blossom j i b x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    have no : z ∉ f.arms := fun m =>
      Bool.noConfusion (fresh.symm.trans (r.known _ (f.contains s m)))
    change (c.merge s k x y).labeled z = true at lz
    by_cases e : f.left = f.right
    · obtain ⟨g,br⟩ := branch e
      let d := c.step s f g
      let t := c.insertArm s k x y f d
      let w := s.pivot d
      change (∃ P a, (c.merge s k x y).labeled a = false ∧
        (c.merge s k x y).path z = P ++ a :: (c.merge s k x y).frag z) ∧
        ((c.merge s k x y).frag z = [z] ∨ ∃ u v, (c.merge s k x y).frag z = [u,v,z])
      rw [br.merge found] at lz ⊢
      change (s.labeled z || z == d.tip || (w.batch c f).contains z) = true at lz
      have ez : z = d.tip := by simpa [un,State.batch_mem,no] using lz
      subst z
      have lab : w.labeled d.tip = true := by simp [w,State.pivot]
      have path : t.path d.tip = s.path d.c ++ [d.bud,d.tip] := by
        have keep : t.path d.tip = s.liftPath d d.tip :=
          (State.install_old (c := c) (paths := w.armsPath f x y) (ret := some (d.g,d.bud))
            (State.old_batch (c := c) (f := f) lab)).1
        rw [keep,State.liftPath,ite_eq_left rfl]
      have fr : t.frag d.tip = [d.tip] := by
        change (if d.tip ∈ w.batch c f then _ else w.frag d.tip) = _
        rw [ite_eq_right (State.old_batch lab)]
        simp [w,State.pivot]
      exact ⟨⟨s.path d.c,d.bud,(br.register (k := k) loc sp r).bud.2,
        by change t.path d.tip = _ ++ _ :: t.frag d.tip; rw [fr,path]⟩,.inl fr⟩
    · rw [reuse_eq e found] at lz
      change (s.labeled z || (s.batch c f).contains z) = true at lz
      simp [un,State.batch_mem,no] at lz


theorem pending_merge (bank : c.Bank) (step : c.model.Mutation c.ChartSource s k t)
    (pend : Pending s z) (lab : t.labeled z = true) :
    ∃ x y, t = c.merge s k x y := by
  have pre := bank.beforeChart (F := F)
  cases step with
  | blossom => exact ⟨_,_,rfl⟩
  | @grow i j u v scan _ _ slot inp unseen hit =>
    have line := ((pre.core _ scan.good).virgin inp unseen).1
    have sp := pre.space _ scan.good
    obtain ⟨a,b⟩ := line.away (.inr pend.1)
    let d := c.make s u v (c.pair v)
    have old : d.old z := sp.old (.inr pend.1)
    change (c.discover s k u v (c.model.edge s u (c.mate v))).labeled z = true at lab
    cases flag : c.model.edge s u (c.mate v) with
    | false =>
      rw [flag] at lab
      simp [discover,lower,prepare,pend.2,b] at lab
    | true =>
      rw [flag] at lab
      change (s.labeled z || z == d.tip || z == c.mate v || (z == v && true)) = true at lab
      simp [pend.2,old.2,a,b] at lab

/-- A bad label has to be born from a pending vertex. Both paths
in this statement use the same guarded history, with a concrete count. -/
def BadBirth (c : Config V) (A : V → V → F) (m : ℕ) (t : State V F) : Prop :=
  ∃ (s w : State V F) (i j k : ℕ) (z : V), i + 1 + j = m ∧
    c.Changes c.ChartSource (c.start A) i s ∧ c.model.Mutation c.ChartSource s k w ∧
    c.Changes c.ChartSource w j t ∧ c.Terminals s ∧ (∃ x y, w = c.merge s k x y) ∧ Pending s z ∧
    w.labeled z = true ∧ w.retired z = false ∧ ¬c.ArmTerminal w z

theorem terminal_or_birth (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (init : c.StageData (c.start A)) (tr : c.Changes c.ChartSource (c.start A) m t)
    (ok : c.ChartSource t) : c.Terminals t ∨ c.BadBirth A m t := by
  induction tr with
  | refl => exact .inl (ArmTerminal.start _ _)
  | @next m s k t tr step ih =>
    rcases ih step.ready.good with old | ⟨u,w,i,j,l,z,count,p,mv,q,bad⟩
    · by_cases yes : c.Terminals t
      · exact .inl yes
      unfold Terminals at yes
      push Not at yes
      obtain ⟨z,lz,rz,bad⟩ := yes
      have un : s.labeled z = false := by
        refine Bool.eq_false_iff.mpr fun e => bad ?_
        have alive := ((ArmStep.mutation bank ne step).live _ e).symm.trans rz
        exact ArmTerminal.old bank ne step (State.LiveSlots.trace bank ne tr).2 (old _ e alive)
          (ArmParts.trace bank ne tr _ e alive)
      cases kz : s.known z with
      | true => exact .inr ⟨s,t,m,0,k,z,rfl,tr,step,.refl,old,
          pending_merge bank step ⟨kz,un⟩ lz,⟨kz,un⟩,lz,rz,bad⟩
      | false =>
        obtain ⟨⟨P,a,ua,path⟩,form⟩ := fresh_short bank ne step kz un lz rz
        have all := tr.next step
        obtain ⟨_,_,_,_,facts,_⟩ := init.trace bank all
        have inner : InnerPiece t z := by
          rcases form with one|⟨u,v,e⟩
          · exact .single lz rz one
          exact (ArmParts.trace bank ne all _ lz rz).three ok lz rz e
        exact (bad (ArmTerminal.pending bank ne all ok facts.active inner ua path)).elim
    · exact .inr ⟨u,w,i,j+1,l,z,by omega,p,mv,q.next step,bad⟩

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Augment
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_completed_or_birth (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    Completed A (project s t x y) (Blocks.active A s \ spent (t.path x ++ t.path y)) ∨
      ∃ m, c.BadBirth (chartAt A s N) m t := by
  intro c
  have h := (hit_data hs bound hit).1
  have ok : c.ChartSource t := ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1⟩,h.2⟩
  obtain ⟨m,tr⟩ := h.1.2.2.2
  have start : c.Seed (chartAt A s N) := seed (Blocks.table A s)
  have support : ∀ u v, Adj (chartAt A s N) u v → u ∈ c.roots ∨ u ∈ c.input := by
    obtain ⟨d,_⟩ := Certified.table_spec hs
    rw [chartAt_eq d]
    exact support_padded d
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  rcases terminal_or_birth (setup_bank bound) ne (start.stage support) tr ok with good|bad
  · have live := (hit_live_parts hs bound hit).1
    have a := outer_data hs bound hit
    obtain ⟨p,i,b,_,_,sx,sy,_⟩ := hit_cursor hs bound hit
    exact .inl (hit_split_completed hs bound hit
      (good.split a.core a.lx (live _ ⟨p,VL.member sx⟩))
      (good.split a.core a.ly (live _ ⟨_,VL.member sy⟩)))
  · exact .inr ⟨m,bad⟩

end UMP.HI.Reverse

namespace UMP.HI.Bulk
open Dictionary Config Cover Layers Reverse
variable {F : Type} [Field F] [DecidableEq F] {n r k : ℕ}
    {s : UMP.Selection n} {A : PairMatrix F r n}

theorem dry.bad_birth (h : dry A s k) :
    let c := setup s (Blocks.active A s) (2*n+r)
    ∃ t j x y, (execute A s (2*n+r) k).1 = .hit t j x y ∧
      ∃ m, c.BadBirth (chartAt A s (2*n+r)) m t := by
  intro c
  obtain ⟨t,j,x,y,hit,_,bad,_⟩ := h.on_path
  exact ⟨t,j,x,y,hit,(hit_completed_or_birth h.1 (Nat.le_add_right _ _) hit).resolve_left
    (fun ok => bad ok.independent)⟩

end UMP.HI.Bulk

namespace UMP.HI.Trial
open Dictionary Config Cover Reverse
variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ} {A : PairMatrix F r n}

theorem failure_bad_birth (h : solve A = none) :
    let s := (run A).last
    let c := setup s (Blocks.active A s) (2*n+r)
    ∃ t j x y, (execute A s (2*n+r) (r/2)).1 = .hit t j x y ∧
      ∃ m, c.BadBirth (chartAt A s (2*n+r)) m t :=
  (failure h).bad_birth

end UMP.HI.Trial
