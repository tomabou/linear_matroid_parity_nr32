import UMP.UnitBatchDense
import UMP.UnitBatchCost

/-! # Array-backed execution of the costed unit phase -/

namespace UMP.UnitBatch.Dense
open UnitPhase.Buffered Virtual
variable {F : Type} [Field F] {r n b q k : ℕ}
    (p : Plan r (n*2) b) (R : Rect.Seed F q k) (hq : 2 ≤ q)

def push (B : Table F r n) (f : Buffer.Factor F r (n*2)) :=
  let t := Buffer.stage B f
  if t.pending.length < b then t else flush R hq p t

theorem push_eq : push p R hq = Buffer.push p R hq := by
  funext B f
  simp only [push,flush_eq,Buffer.push]

def factors (B : Table F r n) (u v : Fin r → F) (x y : Fin r) :
    List (Buffer.Factor F r (n*2)) :=
  let a := Vector.ofFn (coeff u v x y)
  let X := Vector.ofFn (Buffer.read B x)
  let Y := Vector.ofFn (Buffer.read B y)
  [((fun z => (a.get z).1), X.get), ((fun z => (a.get z).2), Y.get)]

variable [DecidableEq F]

def pass : List (Fin n) → Book r n → Table F r n → Report F r n
  | [], a, B => ⟨a,B,0,0⟩
  | i :: xs, a, B =>
    let u := Vector.ofFn fun z => view B z (i,false)
    let v := Vector.ofFn fun z => view B z (i,true)
    match seek a u.get v.get with
    | none => (pass xs a B).charge B (2*r)
    | some (x,y) =>
      let C := (factors B u.get v.get x y).foldl (push p R hq) B
      (pass xs (a.next i x y) C).charge B (2*r + 2*(n*2))

theorem pass_eq (xs : List (Fin n)) (a : Book r n) (B : Table F r n) :
    pass p R hq xs a B = UnitBatch.pass p R hq xs a B := by
  induction xs generalizing a B with
  | nil => rfl
  | cons i xs ih =>
    rw [pass,UnitBatch.pass]
    simp only [ih,push_eq]
    rfl

def finish (A : PairMatrix F r n) : Output F r n :=
  let x := pass p R hq (List.finRange n) (Book.empty r n) (initialBuffer A)
  let T := flush R hq p x.buf
  ⟨x.book.chosen,x.book.active,emit x.book (view T),x.reads,x.probes,T.flushes,T.cost⟩

theorem finish_eq (A : PairMatrix F r n) : finish p R hq A = UnitBatch.finish p R hq A := by
  rw [finish,pass_eq,flush_eq,UnitBatch.finish]

theorem uniform (F : Type) [Field F] [DecidableEq F] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k) (C : ℝ), 0 < C ∧
    ∀ r n : ℕ, ∀ A : PairMatrix F r n, ∀ ha : Admissible A,
      let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
      let z := finish p R hq A
      Result A z ∧
      z.reads = 2*r*n + 2*(n*2)*z.chosen.card ∧
      z.flushes = 2*z.chosen.card / rootUp r + 1 ∧
      (z.work:ℝ) ≤ C * (↑(n*2):ℝ) * r * Real.sqrt r * (r:ℝ)^δ := by
  simp only [finish_eq]
  exact UnitBatch.uniform F hδ
end UMP.UnitBatch.Dense
