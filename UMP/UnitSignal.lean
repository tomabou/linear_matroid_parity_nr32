import UMP.UnitLaunch
import UMP.CostHIScalar

/-! # Projection of the same search to a recorded input or a bare hit -/
namespace UMP.UnitSearch
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink Dictionary
open Augment Cover Meter.Augmented

set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r N k q : ℕ} {s : Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}
    {m : Memory (Node n r N) F} {t : State (Node n r N) F}
    {x y : Node n r N} {j : ℕ}

structure Contact (s : Selection n) (Z : Finset (Fin r))
    (m : Memory (Node n r N) F) (t : State (Node n r N) F) (j : ℕ)
    (x y : Node n r N) : Prop where
  fit : Fits m.desk (setup s Z N) t
  book : Diary (vertices n r N) m.book t j
  actual : m.table = t.A
  lx : t.labeled x = true
  ly : t.labeled y = true

inductive Signal (s : Selection n) (Z : Finset (Fin r)) :
    HI.Result (Memory (Node n r N) F) (Node n r N) →
    HI.Result (State (Node n r N) F × List (Step2 (Node n r N))) (Node n r N) → Prop
  | done {m t ds} : Signal s Z (.done m) (.done (t,ds))
  | hit {m t ds j x y} : Contact s Z m t j x y → Signal s Z (.hit m j x y) (.hit (t,ds) j x y)

omit [Field F] [DecidableEq F] in
theorem Signal.done_eq {u : HI.Result (Memory (Node n r N) F) (Node n r N)}
    {ds} (g : Signal s Z u (.done (t,ds))) : ∃ m, u = .done m := by
  cases g; exact ⟨_,rfl⟩

omit [Field F] [DecidableEq F] in
theorem Signal.hit_eq {u : HI.Result (Memory (Node n r N) F) (Node n r N)}
    {ds} (g : Signal s Z u (.hit (t,ds) j x y)) : ∃ m, u = .hit m j x y ∧ Contact s Z m t j x y := by
  cases g with
  | hit p => exact ⟨_,rfl,p⟩

theorem signal (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (cap : FitsSize n r q) (le : k ≤ r) :
    let v := launch T k
    let w := Heads.run T (2*n+r) k
    Signal s Z v.1 (scheduleLog T (2*n+r) k).1 ∧
      v.1.state.log = w.1.state.2.map thin ∧
      v.1.state.lanes = Heads.lanes (setup s Z (2*n+r)) (scheduleLog T (2*n+r) k).1.state.2 ∧
      v.2 ≤ 2250000*(q+1)*(n*r) := by
  obtain ⟨out,cost⟩ := launch_spec ad h good cap le
  obtain ⟨⟨i,rd⟩,_⟩ := out.state
  dsimp only
  rw [← (Heads.simulation T (2*n+r) k).1,erasure,forget_state]
  refine ⟨?_,rd.log,rd.lanes,cost⟩
  generalize (launch T k).1 = l, (Heads.run T (2*n+r) k).1 = u at out ⊢
  cases out with
  | done => exact .done
  | hit a => exact .hit ⟨a.1.fit,a.1.book,a.1.actual,a.2.2.1,a.2.2.2⟩

theorem recorded_log (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (k : ℕ) :
    (Cells.recorded T N k).2 = (Heads.run T N k).1.state.2 := by
  have e := (Online.search_spec h good big k).1
  rw [← e,erasure,forget_state]
  exact (Cells.recorded_spec h good ad.1 big k).2.1

end UMP.UnitSearch
