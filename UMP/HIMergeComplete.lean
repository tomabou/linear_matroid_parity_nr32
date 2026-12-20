import UMP.HIMergeGuard
import UMP.HIMergeCut

/-!
# Every guarded HI contact gives a completed basis

The argument uses the two actual suffixes, with their original scan
positions, to rule out a first bad birth on every guarded history.
No test on the resulting selection or uniqueness hypothesis is used.
-/

namespace UMP.HI.Config
open Reverse
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {z : V} {k m : ℕ} {A : V → V → F}

theorem merge_birth_terminal (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (init : c.StageData (c.start A)) (tr : c.Changes c.ChartSource (c.start A) m s)
    (step : c.model.Mutation c.ChartSource s k t) (ok : c.ChartSource t)
    (term : c.Terminals s) (pend : Pending s z) (lab : t.labeled z = true)
    (live : t.retired z = false) : c.ArmTerminal t z := by
  obtain ⟨x,y,u,v,a,L,R,f,merge,scan,found,lx,rx,ly,ry,side,pl,pr,path,frag,order,bad⟩ :=
    basic_opposite_cut bank ne init tr step ok term pend lab live
  exact scan.close_cut bank ne init tr term ok pend lab live merge found lx rx ly ry
    side pl pr path frag order bad

theorem no_bad_birth (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (inv : ∀ y ∈ c.input, c.mate (c.mate y) = y)
    (init : c.StageData (c.start A)) : ¬ c.BadBirth A m t := by
  rintro ⟨s,w,i,j,k,z,_,tr,step,_,old,_,pend,lab,live,bad⟩
  exact bad (merge_birth_terminal bank ne init tr step (chart_after_step bank ne inv init tr step)
    old pend lab live)

theorem terminals_trace (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (inv : ∀ y ∈ c.input, c.mate (c.mate y) = y)
    (init : c.StageData (c.start A)) (tr : c.Changes c.ChartSource (c.start A) m t) :
    c.Terminals t := by
  cases tr with
  | refl => exact ArmTerminal.start _ _
  | next tr step =>
    exact (terminal_or_birth bank ne init (tr.next step)
      (chart_after_step bank ne inv init tr step)).resolve_right (no_bad_birth bank ne inv init)

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Augment
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_decomposed (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    (∃ z, SplitArm c t z x (t.path x)) ∧ (∃ z, SplitArm c t z y (t.path y)) := by
  intro c
  obtain ⟨_,tr⟩ := (hit_data hs bound hit).1.1.2.2.2
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have good := terminals_trace (setup_bank bound) ne setup_lines.inv (input_stage hs N) tr
  have live := (hit_live_parts hs bound hit).1
  have a := outer_data hs bound hit
  obtain ⟨p,i,b,_,_,sx,sy,_⟩ := hit_cursor hs bound hit
  exact ⟨good.split a.core a.lx (live _ ⟨p,VL.member sx⟩),
    good.split a.core a.ly (live _ ⟨_,VL.member sy⟩)⟩

theorem hit_rigid (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    Rigid t (t.path x ++ t.path y).toFinset := by
  obtain ⟨l,r⟩ := hit_decomposed hs bound hit
  exact hit_split_rigid hs bound hit l r

theorem hit_completed (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    Completed A (project s t x y) (Blocks.active A s \ spent (t.path x ++ t.path y)) :=
  hit_rigid_completed hs bound hit (hit_rigid hs bound hit)

theorem project_shortest (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    Shortest A s (project s t x y) :=
  hit_shortest hs bound hit ((hit_check hs bound hit).trans
    (rankTest_iff.mpr (hit_completed hs bound hit).independent))

end UMP.HI.Reverse

namespace UMP.HI.Bulk
open Reverse
variable {F : Type} [Field F] [DecidableEq F] {n r k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n}

theorem no_dry : ¬dry A s k := by
  intro h
  obtain ⟨t,j,x,y,hit,_,bad,_⟩ := h.on_path
  exact bad (hit_completed h.1 (Nat.le_add_right _ _) hit).independent

end UMP.HI.Bulk

namespace UMP.HI.Trial
variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ}

theorem succeeds (A : PairMatrix F r n) :
    solve A = some (run A).last ∧ Route A ∅ (run A).path (run A).last ∧
      Optimal A (run A).last := by
  have good := not_not.mp (mt (full A).failure Bulk.no_dry)
  have yes : solve A = some (run A).last := by simp [solve,run,good]
  exact ⟨yes,route yes,optimal yes⟩

end UMP.HI.Trial
