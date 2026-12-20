import UMP.UnitCellBase

/-! # Every initial table entry has a constant scalar program -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

abbrev origin (T : Stored.Packed F s Z) (N : ℕ) :=
  UnitSearch.load T (bits s) (bits Z) (hit_mem s) (hit_mem Z) N

private theorem vget (v : Vector X n) (i : Fin n) : v.get i = v[i.val] := rfl

theorem pair_read (T : Stored.Packed F s Z) (N : ℕ) (i j : Fin n) (u t : Bool) :
    pairAt A (encode s Z T) i.val u j.val t =
      (origin T N (.inl (i,u)) (.inl (j,t)),32) := by
  simp only [pairAt,encode,bit_read,Code.run,Array.getElem?_ofFn,
    dite_eq_left i.isLt,Option.getD_some,choose_run,origin,UnitSearch.load,
    Stored.unpack,Matrix.of_apply,vget]
  cases h : T.pairs[i.val] with
  | none => by_cases h1 : i ∈ s <;> simp [pairValue,field_zero,h,h1]
  | some p =>
    obtain ⟨a,b⟩ := p
    cases u <;> by_cases h1 : i ∈ s <;> simp [pairValue,field_read,h,h1]

theorem single_read (T : Stored.Packed F s Z) (N : ℕ) (i : Fin r) (j : Fin n) (t : Bool) :
    singleAt A (encode s Z T) i.val j.val t =
      (origin T N (.inr (.inl i)) (.inl (j,t)),27) := by
  simp only [singleAt,encode,bit_read,Code.run,Array.getElem?_ofFn,
    dite_eq_left i.isLt,Option.getD_some,origin,UnitSearch.load,
    Stored.unpack,Matrix.of_apply,vget]
  cases h : T.singles[i.val] with
  | none => by_cases h1 : i ∈ Z <;> simp [singleValue,field_zero,h,h1]
  | some p => by_cases h1 : i ∈ Z <;> simp [singleValue,field_read,h,h1]

theorem base_spec (T : Stored.Packed F s Z) (x y : Node n r N) :
    let z := base A (encode s Z T) x y
    z.1 = origin T N x y ∧ z.2 ≤ 36 := by
  rcases x with ⟨i,u⟩|i|d <;> rcases y with ⟨j,t⟩|y|v <;>
    try exact ⟨rfl,by change 5 ≤ 36; decide⟩
  · simp only [base,pair_read A T N]
    exact ⟨trivial,le_rfl⟩
  · simp only [base,single_read A T N]
    exact ⟨trivial,by decide⟩

end UMP.UnitCost.ProbeCell
