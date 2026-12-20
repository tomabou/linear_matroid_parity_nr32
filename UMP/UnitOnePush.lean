import UMP.UnitOneCells

/-! # Charged queue advances

The test uses the current fill level. The potential for a full
materialization is spent exactly when the reference flush count grows.
This count occurs only in the proof.
-/
namespace UMP.UnitOne
open UnitPhase.Buffered Virtual Rect.Scalar
variable {F : Type} [Field F] {r n b q k W : ℕ}
variable (R : Rect.Seed F q k) (hq : 2 ≤ q) (hr : 0 < r) (hb : 0 < b)

/-- Three field writes to the queue node, a counter increment, capacity
test and new record. On a full flush two extra initializers are used. -/
def push (B : Live F r n) (f : Buffer.Factor F r (n*2)) : Live F r n × ℕ :=
  let t := B.fill+1
  let C : Live F r n := ⟨B.base,f::B.pending,t⟩
  if t < b then (C,8) else
    let z := Queue.flush R hq hr hb C.table
    (⟨z.grid,[],0⟩,10+z.steps)

def FlushBound (n W : ℕ) : Prop :=
  ∀ s : Table F r n, s.pending.length ≤ b → (Queue.flush R hq hr hb s).steps ≤ W

theorem flush_grid (B : Table F r n) (hs : B.pending.length ≤ b) :
    (Queue.flush R hq hr hb (live B).table).grid =
      (Buffer.flush (plan (n*2) hr hb) R hq B).base := by
  rw [Queue.dense_flush_eq hq hr hb R (live B).table hs,UnitBatch.Dense.flush_eq]
  rfl

variable {R hq hr hb}

theorem push_spec (hw : FlushBound R hq hr hb n W)
    (B : Table F r n) (hs : B.pending.length < b) (f : Buffer.Factor F r (n*2)) :
    let z := push R hq hr hb (live B) f
    let t := Buffer.push (plan (n*2) hr hb) R hq B f
    z.1 = live t ∧ t.pending.length < b ∧
      z.2 + B.flushes*W ≤ 10 + t.flushes*W := by
  let p := plan (n*2) hr hb
  let C := Buffer.stage B f
  have le : C.pending.length ≤ b := hs
  by_cases h : B.pending.length+1 < b
  · simp only [push,Buffer.push,live,Buffer.stage,List.length_cons,h,↓reduceIte]
    exact ⟨trivial,trivial,by omega⟩
  · have fe : Buffer.push p R hq B f = Buffer.flush p R hq C := by
      simp only [Buffer.push,Buffer.stage,List.length_cons,h,↓reduceIte,C]
    dsimp only
    rw [fe]
    have ge := flush_grid R hq hr hb C le
    have he := hw (live C).table le
    have pe : push R hq hr hb (live B) f =
        (⟨(Queue.flush R hq hr hb (live C).table).grid,[],0⟩,
          10+(Queue.flush R hq hr hb (live C).table).steps) := by
      simp only [push,live,h,↓reduceIte,C,Buffer.stage,List.length_cons]
    rw [pe]
    refine ⟨?_,hb,?_⟩
    · rw [ge]
      rfl
    · change 10+_+B.flushes*W ≤ 10+(B.flushes+1)*W
      rw [Nat.succ_mul]
      omega

variable (R hq hr hb)

/-- Form *both* factors from the same old table before any mutation. -/
def pivot (B : Live F r n) (u v : Vector F r) (x y : Fin r) : Live F r n × ℕ :=
  let d := factors B u v x y
  let h := push R hq hr hb B d.1.1
  let t := push R hq hr hb h.1 d.1.2
  (t.1,d.2+h.2+t.2+4)

variable {R hq hr hb}

theorem pivot_spec (hw : FlushBound R hq hr hb n W)
    (B : Table F r n) (hs : B.pending.length < b)
    (u v : Vector F r) (x y : Fin r) :
    let z := pivot R hq hr hb (live B) u v x y
    let t := Buffer.enqueue (plan (n*2) hr hb) R hq B (UnitBatch.updates B u.get v.get x y)
    z.1 = live t ∧ t.pending.length < b ∧
      z.2 + B.flushes*W ≤ 34 + r*31 + 2*((n*2)*(8*b)) + t.flushes*W := by
  obtain ⟨e,h⟩ := factors_spec B u v x y hs
  let d := factors (live B) u v x y
  obtain ⟨ex,sx,hx⟩ := push_spec hw B hs d.1.1
  obtain ⟨ey,sy,hy⟩ := push_spec hw _ sx d.1.2
  dsimp only [pivot]
  rw [← e,ex]
  simp only [Buffer.enqueue,List.foldl_cons,List.foldl_nil]
  exact ⟨ey,sy,by unfold d at hx hy ⊢; omega⟩

end UMP.UnitOne
