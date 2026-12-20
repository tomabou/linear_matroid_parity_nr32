import UMP.UnitOneRun

/-! # Agreement with the full numerical dictionary

The runtime queue omits the proof counters. We compare the final table
entry by entry through `flush_grid`, and bound the history length using
the independent set computed by this same greedy pass.
-/

namespace UMP.UnitOne
open UnitPhase.Buffered Virtual Rect.Scalar
variable {F : Type} [Field F] [DecidableEq F] {r n q k b W : ℕ}
variable {R : Rect.Seed F q k} {hq : 2 ≤ q} {hr : 0 < r} {hb : 0 < b}

private theorem history_le (R : Rect.Seed F q k) (hq : 2 ≤ q)
    (A : PairMatrix F r n) (p : Plan r (n*2) b) (hb : 0 < b) :
    let t := UnitBatch.pass p R hq (List.finRange n) (UnitBatch.Book.empty r n) (initialBuffer A)
    t.book.history.length ≤ r := by
  obtain ⟨L,hw,_⟩ := UnitBatch.budget_exists p R hq
  have hg : UnitBatch.Correct A (view (initialBuffer A)) (UnitBatch.Book.empty r n) := by
    rw [view_initial]
    exact UnitBatch.Correct.start A
  obtain ⟨_,good,_,hc,_,_⟩ := UnitBatch.pass_spec p R hq
    (Buffer.init_valid (A.submatrix id (addr n).symm) hb L) hw hg rfl
    (List.finRange n) (List.nodup_finRange n) (by simp)
  have hl := good.basis.independent.bound
  dsimp only
  rw [hc]
  omega

private theorem expenses {d e f s l m t : ℕ} (hr : 0 < r) (hn : 0 < n) (hb : 0 < b)
    (hl : l ≤ r) (hs : s ≤ 3*r+2)
    (ht : t ≤ 1 + n*(2048*(r*b)) + m*W + l*(2*((n*2)*(8*b))))
    (hf : f ≤ W) (he : e ≤ 1000*r*(n*2))
    (hd : d ≤ 7+5*r+(1+(5+r*(5+(n*2)*7))+s+t+f+e)) :
    d ≤ 4096*r*(n*2)*b+(m+1)*W := by
  have h1 : r ≤ r*n := Nat.le_mul_of_pos_right _ hn
  have h2 : r*n ≤ r*n*b := Nat.le_mul_of_pos_right _ hb
  have h3 : l*(n*b) ≤ r*(n*b) := Nat.mul_le_mul_right _ hl
  linarith only [hr,hs,ht,hf,he,hd,h1,h2,h3]

theorem run_spec (A : PairMatrix F r n) (hn : 0 < n)
    (hw : FlushBound R hq hr (show 0 < rootUp r from Nat.succ_pos _) n W) :
    let p := plan (n*2) hr (show 0 < rootUp r from Nat.succ_pos _)
    let t := UnitBatch.Dense.finish p R hq A
    let z := run R hq A
    z.1 = UnitFirst.encode t.chosen t.active t.table ∧
      z.2 ≤ 4096*r*(n*2)*(rootUp r)+t.flushes*W := by
  have hb : 0 < rootUp r := Nat.succ_pos _
  let p := plan (n*2) hr hb
  let x := UnitBatch.pass p R hq (List.finRange n) (UnitBatch.Book.empty r n) (initialBuffer A)
  let t := Buffer.flush p R hq x.buf
  let y := pass R hq hr hb (List.finRange n) (UnitBatch.Book.empty r n) (live (initialBuffer A))
  have hl : x.book.history.length ≤ r := history_le R hq A p hb
  obtain ⟨ea,eb,short,cost⟩ := pass_spec hw (List.finRange n)
    (UnitBatch.Book.empty r n) (initialBuffer A) hb
  change y.book = x.book at ea
  change y.buf = live x.buf at eb
  change x.buf.pending.length < rootUp r at short
  have ex : (Queue.flush R hq hr hb (live x.buf).table).grid = t.base :=
    flush_grid R hq hr hb x.buf short.le
  have ep := UnitFirst.emit_eq x.book t.base
  have eo := UnitFirst.emit_le x.book t.base hr hn hl
  have cf := hw (live x.buf).table short.le
  obtain ⟨eq,le⟩ := run_eq R hq A hr
  obtain ⟨st,sc⟩ := UnitFirst.start_spec r n
  dsimp only [finish] at eq le
  rw [load_eq,st] at eq le
  rw [ea,eb,ex,ep] at eq
  rw [ea,eb,ex] at le
  dsimp only
  rw [UnitBatch.Dense.finish_eq]
  refine ⟨eq,?_⟩
  rw [List.length_finRange] at cost
  change y.steps + 0*W + 0*(2*((n*2)*(8*rootUp r))) ≤
    1+n*(2048*(r*rootUp r))+x.buf.flushes*W+x.book.history.length*(2*((n*2)*(8*rootUp r))) at cost
  rw [zero_mul,zero_mul,add_zero,add_zero] at cost
  exact expenses hr hn hb hl sc cost cf eo le

end UMP.UnitOne
