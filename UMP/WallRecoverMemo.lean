import UMP.WallRecoverTerms

/-! # Direct physical offsets and cached coordinates

A record index now reads the record and the exit support by array
lookup. Discovering this support with a coordinate filter is still
expensive. The filter is performed once per record when forming the
array, not once per attempted physical contact. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse
open Records Records.Plan Shell.Chain Matrix
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {xs : List (Records.Pair n r N F)}

@[macro_inline] def lookupArray {α : Type} (xs : List α) : Fin xs.length → α :=
  let a := xs.toArray
  fun i => a[i.val]'(by simp [a])

theorem lookupArray_eq {α : Type} (xs : List α) : lookupArray xs = xs.get := by
  funext i
  simp [lookupArray]

def exitIndex (xs : List (Records.Pair n r N F)) : Fin xs.length → Finset (Coord n r N) :=
  let a := (xs.map fun p => univ.filter fun i => p.exit.value i ≠ 0).toArray
  fun i => a[i.val]'(by simp [a])

theorem exitIndex_eq (i : Fin xs.length) :
    exitIndex xs i = univ.filter (fun z => (xs.get i).exit.value z ≠ 0) := by
  simp [exitIndex]

theorem exitIndex_size {h : Completed A s Z} (c : Contacts h t j ps)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j ps H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) :
    ∑ i, (exitIndex xs i).card ≤ 2*xs.length := by
  calc
    _ ≤ ∑ _ : Fin xs.length, 2 := sum_le_sum fun i _ => by
      rw [exitIndex_eq]
      exact terms_size c mh valid onTable (.inr (.inl i))
    _ = _ := by simp [mul_comm]

section
variable (s Z t j H ps xs)

def memoTerms :=
  let a := exitIndex xs
  fun x : EndsAt xs => match x with
    | .inr (.inl i) => a i
    | x => terms s Z t j H xs x

theorem memoTerms_eq : memoTerms s Z t j H xs = terms s Z t j H xs := by
  funext x
  rcases x with x|x|x
  · rfl
  · exact exitIndex_eq x
  · rfl

def memoNumeric (read : Fin xs.length → Records.Pair n r N F) : ProbeAt xs F :=
  let tip := lookupTip s Z t j H
  let ξ := memoTerms s Z t j H xs
  let v : EndsAt xs → Coord n r N → F := fun x => match x with
    | .inr (.inl i) => (read i).exit.value
    | x => rawValue s Z t j H xs x
  let key : EndsAt xs → EndKey n r N := fun x => match x with
    | .inr (.inl i) => (.inl ((read i).owner,true) : EndKey n r N)
    | x => collapseKey xs x
  let M := Shell.Border.Cuts.alt (Matrix.of (tightTable s Z t j ps))
  Matrix.of fun x y =>
    if clash tip (key x) (key y) then 0
    else ∑ i ∈ ξ x, v x i * ∑ w ∈ ξ y, M i w * v y w

theorem memoNumeric_eq :
    memoNumeric s Z t j H ps xs xs.get = sparseNumeric s Z t j H ps xs := by
  ext x y
  unfold memoNumeric
  rw [memoTerms_eq]
  rcases x with x|x|x <;> rcases y with y|y|y <;> rfl

def memoTable :=
  let read := lookupArray xs
  expanded (fun i => (read i).owner) (fun i => (read i).index-1)
    (installPin s Z t j H xs (memoNumeric s Z t j H ps xs read))

theorem memoTable_eq : memoTable s Z t j H ps xs = ordinaryTable s Z t j H ps xs := by
  simp only [memoTable,lookupArray_eq,memoNumeric_eq]
  rfl

end

end UMP.HI.PhaseLink.Reduced.Static.Join
