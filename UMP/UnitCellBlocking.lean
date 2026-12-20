import UMP.UnitCellSearch

/-! # The blocking phase, including skipped layers and dictionary reconstruction -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

variable {q d : ℕ} (R : Rect.Seed F q d) (hq : 2 ≤ q)
    {b : Buffers F}

def blocking (b : Buffers F) (T : Stored.Packed F s Z) (a : ℕ) :
    UnitSecond.Input F r n × ℕ :=
  let z := search A T (a+1) b
  match z.1.2 with
  | .done _ => (⟨s,Z,T⟩,z.2+100)
  | .hit l j _ _ =>
    let w := solve A R hq z.1.1 s Z l j
    let e := UnitRestore.exchange R hq w.1.last w.1.active T
    (⟨w.1.last,w.1.active,e.1⟩,z.2+w.2+e.2+100)

theorem freeze_le (s : Selection n) (Z : Finset (Fin r)) (v : Mem n r N F) (j : ℕ) :
    (freeze (width n r N) v).2 ≤ (UnitRoot.solveHit R hq s Z v j).2 := by
  dsimp only [UnitRoot.solveHit,UnitWall.prepare]
  rw [UnitSearch.Undo.run_eq]
  omega

theorem blocking_aux (size : Sized n r b) (T : Stored.Packed F s Z) (a : ℕ)
    (pay : (launch T (a+1)).2 ≤ b.2.size)
    (spaceHit : ∀ v j x y, (launch T (a+1)).1 = .hit v j x y →
      (launch T (a+1)).2 + (freeze (width n r (2*n+r)) v).2 ≤ b.2.size) :
    let z := blocking A R hq b T a
    let y := UnitLater.turn R hq T a
    z.1 = y.1 ∧ z.2 ≤ y.2 := by
  dsimp only [blocking,UnitLater.turn]
  obtain ⟨encoded,match',le,space⟩ := search_spec A size T (a+1) pay
  have log := launch_log T (a+1)
  cases h : (launch T (a+1)).1 with
  | done v =>
    rw [h] at match'
    obtain ⟨l,e⟩ := match'.done_eq
    rw [e]
    exact ⟨rfl,Nat.add_le_add_right le 100⟩
  | hit v j x y =>
    rw [h] at match' log
    obtain ⟨l,e,ok⟩ := match'.hit_eq
    rw [e] at space ⊢
    dsimp only [HI.Result.state] at space
    have := spaceHit v j x y h
    have remaining : (freeze (width n r (2*n+r)) v).2 ≤ free l :=
      by omega
    obtain ⟨ds,thin⟩ := log
    obtain ⟨out,cost⟩ := solve_spec A R hq ok thin remaining j
    dsimp only
    rw [encoded,out]
    exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add le cost) _) 100⟩

theorem blocking_spec (size : Sized n r b) (T : Stored.Packed F s Z) (a : ℕ)
    (room : (UnitLater.turn R hq T a).2 ≤ b.2.size) :
    let z := blocking A R hq b T a
    let y := UnitLater.turn R hq T a
    z.1 = y.1 ∧ z.2 ≤ y.2 := by
  apply blocking_aux A R hq size T a
  · dsimp only [UnitLater.turn] at room
    cases h : (launch T (a+1)).1 <;> rw [h] at room <;> dsimp only at room <;> omega
  · intro v j x y h
    dsimp only [UnitLater.turn] at room
    rw [h] at room
    dsimp only at room
    have := freeze_le R hq s Z v j
    omega

end UMP.UnitCost.ProbeCell
