import UMP.RectCore
import UMP.ThreePanelGrid
import UMP.CostSets
import UMP.StoredFast

/-!
# Building the two length-three rectangles from the packed dictionary

A single ordered singleton list is shared by all searches. The ratio
is computed once per column pair and written into a dense vector. The
upper rectangle allocates rows for selected pairs only. Old IDs need no
rank conversion, and the lower rectangle is indexed directly by singleton.
-/
namespace UMP.Dictionary.Three.Batch.Indexed
open Finset CostSets Augment
variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n}

/-- Stored.unpack selects a row case, reads its optional reference,
tests presence, selects an endpoint, reads a pair of scalars and selects
the requested component. Charge the longer (paired row) case. -/
private def scalarAt (T : Stored.Packed F s Z) (i : Index s Z) (j : Fin n) (d : Bool) :
    F × ℕ :=
  (Stored.unpack T i (j,d),1+2+1+1+2+1)

/-- Charge loop control, the row index, and the failed zero test even
on a miss. The successful branch additionally loads the other scalar,
divides, subtracts from zero and records the two fields. -/
private def ratio (T : Stored.Packed F s Z) (j : Fin n) :
    List ↥Z → (Bool × F) × ℕ
  | [] => ((false,0),1+2)
  | x :: xs =>
    let p := scalarAt T (.inr x) j false
    if p.1 ≠ 0 then
      let q := scalarAt T (.inr x) j true
      ((true,-(q.1 / p.1)),1+1+p.2+1+1+q.2+1+1+2)
    else
      let z := ratio T j xs
      (z.1,1+1+p.2+1+1+1+z.2)

private theorem ratio_spec (T : Stored.Packed F s Z) (j : Fin n) (xs : List ↥Z) :
    (ratio T j xs).1 = choose xs (fun x => Stored.unpack T (.inr x) (j,false))
      (fun x => Stored.unpack T (.inr x) (j,true)) ∧
    (ratio T j xs).2 ≤ 24*xs.length+3 := by
  induction xs with
  | nil => simp [ratio,choose]
  | cons x xs ih =>
    by_cases h : Stored.unpack T (.inr x) (j,false) = 0
    · simpa [ratio,scalarAt,choose,h] using
        And.intro ih.1 (show 13+(ratio T j xs).2 ≤ 24*(xs.length+1)+3 by omega)
    · simp [ratio,scalarAt,choose,h]; omega

private def coefficients (T : Stored.Packed F s Z) : Vector (Bool × F) n × ℕ :=
  let rows := diff Z ∅
  (Vector.ofFn fun j => (ratio T j rows.1).1,
    rows.2.length + 2 + ∑ j : Fin n, ((ratio T j rows.1).2+2+2))

private theorem coefficients_spec (T : Stored.Packed F s Z) :
    (coefficients T).1.get = choice (Stored.unpack T) ∧
    (coefficients T).2 ≤ 22*r+7+n*(24*r+7) := by
  obtain ⟨eq,len,steps⟩ := diff_spec Z ∅
  constructor
  · funext j
    simp [coefficients,(ratio_spec _ _ _).1,eq,choice]
  · have h : (∑ j : Fin n, ((ratio T j (diff Z ∅).1).2+2+2)) ≤ n*(24*r+7) := by
      calc
        _ ≤ ∑ _j : Fin n, (24*r+7) := by
          apply sum_le_sum
          intro j _
          have := (ratio_spec T j (diff Z ∅).1).2
          omega
        _ = _ := by simp
    simp only [coefficients]
    omega

/-- Load the two coefficient fields, read both endpoint scalars, flip
the bit, multiply, add and negate. -/
private def upperCell (T : Stored.Packed F s Z) (q : Vector (Bool × F) n)
    (i : Old s) (j : Fin n) : F × ℕ :=
  let c := q.get j
  let a := scalarAt T (.inl i) j c.1
  let b := scalarAt T (.inl i) j (!c.1)
  (-(a.1+c.2*b.1),2+a.2+1+b.2+3)

private def upperRow (T : Stored.Packed F s Z) (q : Vector (Bool × F) n)
    (i : ↥s) : Vector (F × F) n × ℕ :=
  (Vector.ofFn fun j => ((upperCell T q (i,false) j).1,(upperCell T q (i,true) j).1),
    2 + ∑ j : Fin n, ((upperCell T q (i,false) j).2+(upperCell T q (i,true) j).2+2+2))

private def upper (T : Stored.Packed F s Z) (q : Vector (Bool × F) n) :
    Vector (Option (Vector (F × F) n)) n × ℕ :=
  let m := scatterSet s
  let get (i : Fin n) :=
    if h : m.1[i.val] = true then
      let a := upperRow T q ⟨i,(scatterSet_bit s i).mp h⟩
      (some a.1,a.2+1+1+1+2)
    else (none,1+1+1+2)
  (Vector.ofFn fun i => (get i).1,m.2.length+2+∑ i : Fin n, (get i).2)

private def lower (T : Stored.Packed F s Z) (q : Vector (Bool × F) n) :
    Vector (Option (Vector F n)) r × ℕ :=
  let m := scatterSet Z
  let get (x : Fin r) :=
    if h : m.1[x.val] = true then
      let z : ↥Z := ⟨x,(scatterSet_bit Z x).mp h⟩
      let f := fun j => scalarAt T (.inr z) j (!(q.get j).1)
      (some (Vector.ofFn fun j => (f j).1),2+(∑ j : Fin n, ((f j).2+1+1+1+2))+1+1+1+2)
    else (none,1+1+1+2)
  (Vector.ofFn fun x => (get x).1,m.2.length+2+∑ x : Fin r, (get x).2)

omit [DecidableEq F] in
private theorem upper_le (T : Stored.Packed F s Z) (q : Vector (Bool × F) n) :
    (upper T q).2 ≤ 7*n+4+n*5+s.card*(2+n*48) := by
  have h : (∑ i : Fin n, (5 + if i ∈ s then 2+n*48 else 0)) = n*5+s.card*(2+n*48) := by
    rw [sum_add_distrib,← Finset.sum_filter]
    simp
  rw [Nat.add_assoc (7*n+4),← h]
  apply Nat.add_le_add
  · have := scatterSet_le s
    omega
  · apply sum_le_sum
    intro i _
    by_cases hi : i ∈ s
    · simp [hi,(scatterSet_bit s i).mpr hi,upperRow,upperCell,scalarAt]
      omega
    · simp [hi,mt (scatterSet_bit s i).mp hi]

omit [DecidableEq F] in
private theorem lower_le (T : Stored.Packed F s Z) (q : Vector (Bool × F) n) :
    (lower T q).2 ≤ 7*r+4+r*(7+n*13) := by
  rw [show r*(7+n*13) = ∑ _x : Fin r, (7+n*13) by simp]
  apply Nat.add_le_add
  · have := scatterSet_le Z
    omega
  · apply sum_le_sum
    intro x _
    by_cases hx : x ∈ Z
    · simp [(scatterSet_bit Z x).mpr hx,scalarAt]; omega
    · simp [mt (scatterSet_bit Z x).mp hx]; omega

def indexedBank (T : Stored.Packed F s Z) : Bank s Z F × ℕ :=
  let q := coefficients T
  let u := upper T q.1
  let l := lower T q.1
  let hi (i : Old s) (j : New s) :=
    match u.1.get i.1.val with
    | none => 0
    | some a => if i.2 then (a.get j.val).2 else (a.get j.val).1
  let lo (j : New s) (x : ↥Z) :=
    match l.1.get x.val with
    | none => 0
    | some a => a.get j.val
  ((hi,lo,fun _ => true),q.2+u.2+l.2+3)

theorem indexedBank_eq (T : Stored.Packed F s Z) :
    (indexedBank T).1 = startBank (Stored.unpack T) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i j
    rcases i with ⟨i,b⟩
    cases b <;> simp [indexedBank,upper,upperRow,upperCell,scalarAt,
      (scatterSet_bit s i.val).mpr i.property,(coefficients_spec T).1,startBank]
  · funext j x
    simp [indexedBank,lower,scalarAt,(scatterSet_bit Z x.val).mpr x.property,
      (coefficients_spec T).1,startBank]

theorem indexedBank_le (T : Stored.Packed F s Z) (h : Completed A s Z) (ad : Admissible A) :
    (indexedBank T).2 ≤ 1000*(n*r) := by
  have hr := ad.1
  have hn : 0 < n := by
    have u := Matrix.rank_le_card_width A
    rw [ad.2] at u
    have : r ≤ 2*n := by simpa [Nat.mul_comm] using u
    omega
  have small : s.card ≤ r := by have := h.2; omega
  have a := (coefficients_spec T).2
  have b := upper_le T (coefficients T).1
  have c := lower_le T (coefficients T).1
  simp only [indexedBank]
  nlinarith [Nat.le_mul_of_pos_left r hn,Nat.le_mul_of_pos_right n hr]

end UMP.Dictionary.Three.Batch.Indexed
