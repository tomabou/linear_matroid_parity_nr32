import UMP.UnitModel
import UMP.Initial

/-! # Detect every admissible singleton in linear input time

Search for a nonzero row in the two input columns. A second scan tests
cross products with that one row. If there is no such row the sentinel
load is zero, so every determinant test fails.
-/
namespace UMP.UnitCost

theorem seek_spec (p : ℕ → Bool × ℕ) (m : ℕ) (l : List ℕ) :
    ((seek p m l).1 ∈ l ∧ (p (seek p m l).1).1 = true) ∨
    ((seek p m l).1 = m ∧ ∀ i ∈ l, (p i).1 ≠ true) := by
  induction l with
  | nil => simp [seek]
  | cons i l ih =>
    by_cases h : (p i).1 = true
    · left
      simp [seek,h]
    · simp only [seek,h]
      rcases ih with ⟨a,b⟩|⟨a,b⟩
      · exact .inl ⟨List.mem_cons_of_mem _ a,b⟩
      · right
        refine ⟨a,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact h
        · exact b j hj

theorem seek_le (p : ℕ → Bool × ℕ) (m k : ℕ) (h : ∀ i, (p i).2 ≤ k) (l : List ℕ) :
    (seek p m l).2 ≤ 1 + l.length * (k + 3) := by
  induction l with
  | nil => simp [seek]
  | cons i l ih =>
    have := h i
    simp only [seek,List.length_cons,Nat.succ_mul]
    split <;> dsimp <;> omega

variable {F X : Type} [Field F] [DecidableEq F] {r n : ℕ}

theorem find_spec (A : PairMatrix F r n) (b : Code F X ℕ) (p : Code F (X × ℕ) Bool) (x : X) :
    let m := (b.run A x).1
    let j := ((Code.find b p).run A x).1
    (j < m ∧ (p.run A (x,j)).1 = true) ∨
    (j = m ∧ ∀ i < m, (p.run A (x,i)).1 ≠ true) := by
  simp only [Code.run]
  simpa only [List.mem_range] using
    seek_spec (fun i => p.run A (x,i)) (b.run A x).1 (List.range (b.run A x).1)

theorem find_le (A : PairMatrix F r n) (b : Code F X ℕ) (p : Code F (X × ℕ) Bool) (x : X)
    (k : ℕ) (h : ∀ i, (p.run A (x,i)).2 ≤ k) :
    ((Code.find b p).run A x).2 ≤
      (b.run A x).2 + 2 + (b.run A x).1 * (k+3) := by
  have H := seek_le (fun i => p.run A (x,i)) (b.run A x).1 k h (List.range (b.run A x).1)
  simp only [List.length_range] at H
  simp only [Code.run]
  omega

namespace Probe
open Code

def load (i j : Code F X ℕ) (b : Bool) : Code F X F :=
  .pipe (.both (.both i j) (.bit b)) .entry

def first : Code F (ℕ × ℕ) Bool :=
  .branch (.pipe (load .snd .fst false) .isZero)
    (.pipe (.pipe (load .snd .fst true) .isZero) .flip) (.bit true)

def det : Code F ((ℕ × ℕ) × ℕ) Bool :=
  let j : Code F ((ℕ × ℕ) × ℕ) ℕ := .pipe .fst .fst
  let x : Code F ((ℕ × ℕ) × ℕ) ℕ := .pipe .fst .snd
  let y : Code F ((ℕ × ℕ) × ℕ) ℕ := .snd
  let a := pipe (both (load x j false) (load y j true)) .mul
  let b := pipe (both (load y j false) (load x j true)) .mul
  .pipe (.pipe (.pipe (.both a b) .sub) .isZero) .flip

def row : Code F ℕ ℕ := .find .rows first

def test : Code F ℕ Bool :=
  .pipe (.both .arg row) (.pipe (.both (.find .rows det) .rows) .lt)

variable (A : PairMatrix F r n)

theorem first_spec (j : Fin n) (i : Fin r) :
    (first.run A (j.val,i.val)).1 = true ↔
    A i (j,false) ≠ 0 ∨ A i (j,true) ≠ 0 := by
  by_cases h : A i (j,false) = 0 <;> simp [first,load,Code.run,cell,i.isLt,j.isLt,h]

theorem first_le (j i : ℕ) : (first.run A (j,i)).2 ≤ 26 := by
  by_cases h : cell A i j false = 0 <;> simp [first,load,Code.run,h]

theorem det_spec (j : Fin n) (x y : Fin r) :
    (det.run A ((j.val,x.val),y.val)).1 = true ↔ rowCross A j x y := by
  simp [det,load,Code.run,cell,x.isLt,y.isLt,j.isLt,rowCross,sub_eq_zero]

theorem det_default (j y : ℕ) : (det.run A ((j,r),y)).1 ≠ true := by
  simp [det,load,Code.run,cell]

theorem det_le (j x y : ℕ) : (det.run A ((j,x),y)).2 ≤ 70 := by
  simp only [det,load,Code.run]
  decide

theorem test_le (j : ℕ) : (test.run A j).2 ≤ 20 + r * 102 := by
  have h := find_le A .rows first j 26 (first_le A j)
  have g := find_le A .rows det (j,(row.run A j).1) 70 (det_le A j _)
  simp only [test,row,Code.run] at h g ⊢
  omega

theorem test_spec (j : Fin n) : (test.run A j.val).1 = true ↔ Independent A {j} := by
  let x := (row.run A j.val).1
  change decide (((find .rows det).run A (j.val,x)).1 < r) = true ↔ _
  rw [decide_eq_true_eq,singleton_iff]
  have a : (x < r ∧ (first.run A (j.val,x)).1 = true) ∨
      (x = r ∧ ∀ i < r, (first.run A (j.val,i)).1 ≠ true) := find_spec A .rows first j.val
  have b := find_spec A .rows det (j.val,x)
  generalize ((find .rows det).run A (j.val,x)).1 = y at *
  change (y < r ∧ (det.run A ((j.val,x),y)).1 = true) ∨
      (y = r ∧ ∀ i < r, (det.run A ((j.val,x),i)).1 ≠ true) at b
  let c : Fin r → F := fun i => A i (j,false)
  let d : Fin r → F := fun i => A i (j,true)
  rcases b with ⟨hy,ok⟩|⟨hy,no⟩
  · refine iff_of_true hy ?_
    rcases a with ⟨hx,_⟩|⟨hx,_⟩
    · exact ⟨⟨x,hx⟩,⟨y,hy⟩,(det_spec A j ⟨x,hx⟩ ⟨y,hy⟩).mp ok⟩
    · rw [hx] at ok
      exact (det_default A j y ok).elim
  · refine iff_of_false (by omega) ?_
    rintro ⟨i,k,hik⟩
    change Root.Cross c d i k at hik
    rcases a with ⟨hx,ok⟩|⟨_,none⟩
    · let pivot : Fin r := ⟨x,hx⟩
      have nz : Root.Incident c d pivot := (first_spec A j pivot).mp ok
      have tied (l : Fin r) : ¬ Root.Cross c d pivot l :=
        fun h => no l.val l.isLt ((det_spec A j pivot l).mpr h)
      exact Root.tied_rows nz (fun h => tied i h.flip) (tied k) hik
    · exact none i.val i.isLt ((first_spec A j i).mpr hik.left)

end Probe
end UMP.UnitCost
