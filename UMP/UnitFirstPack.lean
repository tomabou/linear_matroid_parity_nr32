import UMP.UnitFirstBook
import UMP.UnitBatchPack
import UMP.SweepBuffer

/-!
# Packing the length-one dictionary and both membership masks

The final queue flush has already produced a tabulated matrix. For each
pair, including every rejected pair, search the bounded history once.
Copy both physical rows only on a successful search. Each active singleton
requires a single row copy. Empty vectors encode absent rows.
-/
namespace UMP.UnitFirst
open Finset UnitBatch UnitPhase.Buffered Virtual
variable {F : Type} {r n : ℕ}

abbrev Row (F : Type) := Array (F × F)
abbrev Encoded (F : Type) :=
  Array Bool × Array Bool × Array (Row F × Row F) × Array (Row F)

def pairValue : Option (Stored.Line F n × Stored.Line F n) → Row F × Row F
  | some (x,y) => (x.toArray,y.toArray)
  | none => (#[],#[])

def singleValue : Option (Stored.Line F n) → Row F
  | some z => z.toArray
  | none => #[]

/-- Specification of the physical output. All set membership in this
definition is proof-side. The implementation obtains the flags while
looking up the active rows. -/
def encode (s : Selection n) (Z : Finset (Fin r)) (T : Stored.Packed F s Z) : Encoded F :=
  (Array.ofFn fun i : Fin n => decide (i ∈ s),
   Array.ofFn fun z : Fin r => decide (z ∈ Z),
   Array.ofFn fun i => pairValue (T.pairs.get i),
   Array.ofFn fun z => singleValue (T.singles.get z))

private abbrev Owner (n r : ℕ) := Fin n × Fin r × Fin r

/-- On the found node read both row indices. A miss reads the next link.
This procedure never scans a history again to locate the second row. -/
private def locate (i : Fin n) : List (Owner n r) → Option (Owner n r) × ℕ
  | [] => (none,1)
  | p::ps =>
    if p.1 == i then (some p,1+1+1+1+2)
    else
      let z := locate i ps
      (z.1,1+1+1+1+1+z.2)

private theorem locate_spec (i : Fin n) (ps : List (Owner n r)) :
    (locate i ps).1 = ps.find? (fun p => p.1 == i) ∧
    (locate i ps).2 ≤ 6*ps.length+1 := by
  induction ps with
  | nil => simp [locate]
  | cons p ps ih =>
    by_cases h : p.1 = i <;> simp [locate,h,ih.1] <;> omega

private theorem locate_none (a : Book r n) (i : Fin n)
    (h : (locate i a.history).1 = none) : i ∉ a.chosen := by
  rw [(locate_spec _ _).1] at h
  intro mem
  obtain ⟨p,hp,e⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  exact List.find?_eq_none.mp h p hp (by simp [e])

private theorem locate_some (a : Book r n) (i : Fin n) (p : Owner n r)
    (h : (locate i a.history).1 = some p) : i ∈ a.chosen := by
  rw [(locate_spec _ _).1] at h
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨p,List.mem_of_find?_eq_some h,by simpa using List.find?_some h⟩)

variable [Field F]

/-- The matrix is the stored array returned by the last flush. A scalar
address uses an endpoint bit, a multiplication and an addition. A load
reads a row reference and a field element. Charge the two scalar stores
and the guard and increment of this iteration. -/
private def columnCell (B : Matrix (Fin r) (Fin (n*2)) F) (x : Fin r) (i : Fin n) :
    (F × F) × ℕ :=
  let j := addr n (i,false)
  let k := addr n (i,true)
  ((B x j, B x k), 2*3+2*2+2+2)

/-- The sum denotes the cost projection of the same cell evaluations,
with initialization and the final loop test. -/
private def copy (B : Matrix (Fin r) (Fin (n*2)) F) (x : Fin r) : Row F × ℕ :=
  (Array.ofFn fun i => (columnCell B x i).1,
    2 + ∑ i : Fin n, (columnCell B x i).2)

private theorem copy_spec (B : Matrix (Fin r) (Fin (n*2)) F) (x : Fin r) :
    (copy B x).1 = (Stored.line (view (Buffer.init B) x)).toArray ∧
    (copy B x).2 = 14*n+2 := by
  simp [copy,columnCell,Stored.line,view_apply,Buffer.init,Buffer.value, Nat.mul_comm,Nat.add_comm]

private def pair (a : Book r n) (B : Matrix (Fin r) (Fin (n*2)) F) (i : Fin n) :
    (Bool × Row F × Row F) × ℕ :=
  let owner := locate i a.history
  match owner.1 with
  | none => ((false,#[],#[]),owner.2+1+3)
  | some (_,x,y) =>
    let p := copy B x
    let q := copy B y
    ((true,p.1,q.1),owner.2+1+p.2+q.2+3)

private theorem pair_spec (a : Book r n) (B : Matrix (Fin r) (Fin (n*2)) F) (i : Fin n) :
    (pair a B i).1.1 = decide (i ∈ a.chosen) ∧
    (pair a B i).1.2 = pairValue ((UnitBatch.emit a (view (Buffer.init B))).pairs.get i) ∧
    (pair a B i).2 ≤ 6*a.history.length+5 + if i ∈ a.chosen then 2*(14*n+2) else 0 := by
  have own := locate_spec i a.history
  cases h : (locate i a.history).1 with
  | none =>
    have off := locate_none a i h
    simp [pair,h,off,UnitBatch.emit,Book.slot,← own.1,pairValue]
    omega
  | some p =>
    obtain ⟨j,x,y⟩ := p
    have on := locate_some a i _ h
    simp [pair,h,on,UnitBatch.emit,Book.slot,← own.1,pairValue,
      (copy_spec _ _).1,(copy_spec _ _).2]
    omega

private def single (a : Book r n) (B : Matrix (Fin r) (Fin (n*2)) F) (x : Fin r) :
    (Bool × Row F) × ℕ :=
  if a.live[x.val] then
    let p := copy B x
    ((true,p.1),1+1+p.2+2)
  else ((false,#[]),1+1+2)

private theorem single_spec (a : Book r n) (B : Matrix (Fin r) (Fin (n*2)) F) (x : Fin r) :
    (single a B x).1.1 = decide (x ∈ a.active) ∧
    (single a B x).1.2 = singleValue ((UnitBatch.emit a (view (Buffer.init B))).singles.get x) ∧
    (single a B x).2 ≤ 14*n+6 := by
  cases h : a.live[x.val] <;>
    simp [single,h,UnitBatch.emit,singleValue,(copy_spec _ _).1,(copy_spec _ _).2]; omega

/-- Tabulate once per label and split the two masks and the row data.
For pairs the tabulation pays for the three writes above. The two
output projections read and write three scalar slots, with loop
control for all three passes. The singleton case has two slots. -/
def emit (a : Book r n) (B : Matrix (Fin r) (Fin (n*2)) F) : Encoded F × ℕ :=
  let p := Vector.ofFn (pair a B)
  let z := Vector.ofFn (single a B)
  ((Array.ofFn fun i => (p.get i).1.1,
    Array.ofFn fun x => (z.get x).1.1,
    Array.ofFn fun i => (p.get i).1.2,
    Array.ofFn fun x => (z.get x).1.2),
    6*2 + (∑ i : Fin n, ((p.get i).2+3*2+2*3)) +
           ∑ x : Fin r, ((z.get x).2+3*2+2*2))

theorem emit_eq (a : Book r n) (B : Matrix (Fin r) (Fin (n*2)) F) :
    (emit a B).1 = encode a.chosen a.active (UnitBatch.emit a (view (Buffer.init B))) := by
  simp only [emit,encode,Rect.vec_get,(pair_spec _ _ _).1,(pair_spec _ _ _).2.1,
    (single_spec _ _ _).1,(single_spec _ _ _).2.1]

theorem emit_le (a : Book r n) (B : Matrix (Fin r) (Fin (n*2)) F)
    (hr : 0 < r) (hn : 0 < n) (len : a.history.length ≤ r) :
    (emit a B).2 ≤ 1000*r*(n*2) := by
  have size : a.chosen.card ≤ r := by
    apply le_trans (List.toFinset_card_le _)
    simpa using len
  have realPairs : (∑ i : Fin n, ((pair a B i).2+3*2+2*3)) ≤
      n*(6*a.history.length+5+12) + a.chosen.card*(2*(14*n+2)) := by
    calc
      _ ≤ ∑ i : Fin n, ((6*a.history.length+5+12) +
          if i ∈ a.chosen then 2*(14*n+2) else 0) := by
        apply sum_le_sum
        intro i _
        have := (pair_spec a B i).2.2
        omega
      _ = _ := by
        rw [sum_add_distrib,← Finset.sum_filter]
        simp
  have singles : (∑ x : Fin r, ((single a B x).2+3*2+2*2)) ≤ r*(14*n+16) := by
    calc
      _ ≤ ∑ _x : Fin r, (14*n+16) := by
        apply sum_le_sum
        intro x _
        have := (single_spec a B x).2.2
        omega
      _ = _ := by simp
  simp only [emit, Rect.vec_get]
  nlinarith [Nat.le_mul_of_pos_left n hr, Nat.le_mul_of_pos_left r hn]

end UMP.UnitFirst
