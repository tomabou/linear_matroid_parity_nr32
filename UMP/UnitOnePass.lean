import UMP.UnitOnePush
import UMP.UnitFirstBook

/-! # One pass over all input pairs

Two column snapshots and the live-row search are charged on failures as
well as successes. Only successes allocate row snapshots and a pivot.
The history and the materialization counters on the right of the bound
refer to this same pass, via the simultaneous equality proof.
-/
namespace UMP.UnitOne
open UnitPhase.Buffered Virtual
variable {F : Type} [Field F] [DecidableEq F] {r n b q k W : ℕ}
variable (R : Rect.Seed F q k) (hq : 2 ≤ q) (hr : 0 < r) (hb : 0 < b)

structure Report (F : Type) (r n : ℕ) where
  book : UnitBatch.Book r n
  buf : Live F r n
  steps : ℕ

/-- Iteration over the canonical index interval. Test the bound, advance
the index and dispatch on the scan result. On success the two returned
indices and new state are forwarded to the next iteration. -/
def pass : List (Fin n) → UnitBatch.Book r n → Live F r n → Report F r n
  | [],a,B => ⟨a,B,1⟩
  | i::xs,a,B =>
    let u := column B i false
    let v := column B i true
    let s := UnitFirst.seek a u.1 v.1
    let base := 3+u.2+v.2+s.2
    match s.1 with
    | none =>
      let z := pass xs a B
      ⟨z.book,z.buf,base+z.steps⟩
    | some (x,y) =>
      let t := pivot R hq hr hb B u.1 v.1 x y
      let d := UnitFirst.next a i x y
      let z := pass xs d.1 t.1
      ⟨z.book,z.buf,base+t.2+d.2+4+z.steps⟩

variable {R hq hr hb}

theorem pass_spec (hw : FlushBound R hq hr hb n W)
    (xs : List (Fin n)) (a : UnitBatch.Book r n) (B : Table F r n)
    (hs : B.pending.length < b) :
    let z := pass R hq hr hb xs a (live B)
    let t := UnitBatch.pass (plan (n*2) hr hb) R hq xs a B
    z.book = t.book ∧ z.buf = live t.buf ∧ t.buf.pending.length < b ∧
      z.steps + B.flushes*W + a.history.length*(2*((n*2)*(8*b))) ≤
        1+xs.length*(2048*(r*b)) + t.buf.flushes*W +
          t.book.history.length*(2*((n*2)*(8*b))) := by
  induction xs generalizing a B with
  | nil => exact ⟨rfl,rfl,hs,by simp only [pass,UnitBatch.pass,List.length_nil,zero_mul,add_zero]; omega⟩
  | cons i xs ih =>
    let u := column (live B) i false
    let v := column (live B) i true
    obtain ⟨eu,hu⟩ := column_spec B i false hs
    obtain ⟨ev,hv⟩ := column_spec B i true hs
    obtain ⟨es,hsc⟩ := UnitFirst.seek_spec a u.1 v.1
    unfold u v at es hsc
    rw [eu,ev] at es
    have h₁ : r ≤ r*b := Nat.le_mul_of_pos_right _ hb
    have hbase :
        3+(column (live B) i false).2+(column (live B) i true).2+
          (UnitFirst.seek a u.1 v.1).2 + 34+r*31+20+4 ≤ 2048*(r*b) := by
      unfold u v
      linarith only [hu,hv,hsc,hr,h₁]
    unfold u v at hbase
    dsimp only
    rw [pass,UnitBatch.pass]
    dsimp only
    rw [es]
    cases e : UnitBatch.seek a (col B i false) (col B i true) with
    | none =>
      obtain ⟨ea,eb,ep,h⟩ := ih a B hs
      refine ⟨ea,eb,ep,?_⟩
      simp only [UnitBatch.Report.charge,List.length_cons]
      rw [Nat.succ_mul xs.length]
      omega
    | some xy =>
      rcases xy with ⟨x,y⟩
      obtain ⟨et,ht⟩ := UnitFirst.next_spec a i x y
      obtain ⟨ep,sp,hp⟩ := pivot_spec hw B hs u.1 v.1 x y
      unfold u v at ep sp hp
      rw [eu,ev] at ep sp hp
      obtain ⟨ea,eb,el,h⟩ := ih (a.next i x y) _ sp
      dsimp only
      rw [ep,et]
      refine ⟨ea,eb,el,?_⟩
      have len : (a.next i x y).history.length = a.history.length+1 := rfl
      rw [len,Nat.succ_mul a.history.length] at h
      simp only [UnitBatch.Report.charge,List.length_cons]
      rw [Nat.succ_mul xs.length]
      omega

end UMP.UnitOne
