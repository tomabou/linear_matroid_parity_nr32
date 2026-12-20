import UMP.UnitIndexFill
import UMP.UnitIndexKeys

/-! # One table implements ranks, first hits and ordered deduplication -/

namespace UMP.UnitCost.DirectIndex
open UnitSearch UnitWall Sparse
set_option synthInstance.maxSize 4096
variable {K X Y F : Type} [Field F] [DecidableEq F] {n r N m : ℕ} (A : PairMatrix F r n)


variable (d : Layout K) (f : X → K) (b : Buffers ℕ)

structure Page (X : Type) where
  table : Table
  rows : Array (Option X)
  kept : List X

/-- Here the records are already labelled, so the fee is for the
directory itself, including the materialization of the record vector. -/
def prepare (l : List X) : Page X × ℕ :=
  let z := fill A d f b l
  (⟨z.1.1,(l.map some).toArray,z.1.2⟩,z.2+6+10*l.length)

def ask (p : Page X) (k : K) :=
  let a := Table.probe A d p.table k
  let test := Code.eq.run A (a.1,0)
  if test.1 then ((a.1,(none : Option X)),a.2+test.2+6)
  else
    let i := Code.minus.run A (p.table.used,a.1)
    let u := Code.read.run A ((p.rows,i.1),none)
    ((a.1,u.1),a.2+test.2+i.2+u.2+12)

theorem ask_le (p : Page X) (k : K) : (ask A d p k).2 ≤ d.fee+46 := by
  have t := (Table.probe_spec A d p.table k).2
  simp only [ask,Code.run]
  by_cases h : (Table.probe A d p.table k).1 = 0 <;> simp [h] <;> omega

variable [DecidableEq K] {l : List X}

theorem ask_eq (fits : Fits d f b l) (k : K) :
    (ask A d (prepare A d f b l).1 k).1 = ((UnitWall.rank l f k).val,UnitWall.indexed f l k) := by
  have p := complete A d f b fits
  have e := (Table.probe_spec A d (fill A d f b l).1.1 k).1.trans (p.first k)
  simp only [ask,prepare,Code.run,e,p.used,first,decide_eq_true_eq]
  split
  · rfl
  · rw [List.getElem?_toArray,List.getElem?_map]
    cases l[l.length-number f l k]? <;> rfl

/-- No injectivity is assumed of the labels, and there is no restriction
on the query. Only the actual writes must land inside the address area. -/
theorem directory (fits : Fits d f b l) (price : d.fee ≤ 540) :
    let z := prepare A d f b l
    z.1.kept = (UnitWall.unique f l).2 ∧ z.2 ≤ 8 + 1230*l.length ∧
      ∀ k, (ask A d z.1 k).1 = ((UnitWall.rank l f k).val,UnitWall.indexed f l k) ∧
        (ask A d z.1 k).2 ≤ 586 := by
  have p := complete A d f b fits
  refine ⟨p.last,?_,fun k => ⟨ask_eq A d f b fits k,(ask_le A d _ k).trans (by omega)⟩⟩
  dsimp only [prepare]
  have bound := p.charge.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right l.length (show 2*d.fee+140 ≤ 1220 by omega)) 2)
  omega

end UMP.UnitCost.DirectIndex
