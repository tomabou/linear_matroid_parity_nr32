import UMP.CostRectQueue

/-! # Rectangular products on ordinary arrays

Each input shape is the specified rectangle. A missing row or entry is
zero. Excess rows and entries are ignored. The wrapper copies in both
rectangles using two guarded scalar accesses per cell, and copies out
each answer. There is no preliminary traversal to validate shapes.
-/

namespace UMP.Rect.Scalar.Tile
open Virtual
variable {F : Type} [Field F] {q k a b c : ℕ}

/-- A guarded access pays for the test and either a read or a default. -/
def arrayCell (A : Array (Array F)) (i j : ℕ) : F × ℕ :=
  (((A[i]?.getD #[])[j]?).getD 0,2+2)

def arrayGrid (a b : ℕ) (A : Array (Array F)) : Matrix (Fin a) (Fin b) F :=
  Matrix.of fun i j => (arrayCell A i j).1

private def copyIn (a b : ℕ) (A : Array (Array F)) : Built F a b :=
  ⟨table fun i j => (arrayCell A i j).1,
    2 + ∑ i : Fin a, (5 + ∑ j : Fin b, ((arrayCell A i j).2+3))⟩

def toRows (T : Matrix (Fin a) (Fin c) F) : Array (Array F) :=
  Array.ofFn fun i => Array.ofFn (T i)

/-- A scalar fetch (or a constant zero in the empty inner case), a
write, and two loop operations. A row pays for the inner loop headers,
its reference write, guard and increment. -/
private def copyOut (T : Matrix (Fin a) (Fin c) F) : Array (Array F) × ℕ :=
  (toRows T,2+∑ _ : Fin a, (5+∑ _ : Fin c,(1+3)))

/-- The dimension order is (rows, inner, columns). Eight tuple projections
are followed by one or two tests. A zero row count returns immediately,
and zero inner length needs no input reads. -/
def arrayProduct (R : Seed F q k) (hq : 2 ≤ q)
    (x : (ℕ × ℕ × ℕ) × Array (Array F) × Array (Array F)) : Array (Array F) × ℕ :=
  let a := x.1.1
  let b := x.1.2.1
  let c := x.1.2.2
  if ha : 0 < a then
    if hb : 0 < b then
      let X := copyIn a b x.2.1
      let Y := copyIn b c x.2.2
      let u := product R hq ha hb X.grid Y.grid
      let z := copyOut u.grid
      (z.1,10+X.steps+Y.steps+u.steps+z.2)
    else
      let z := copyOut (0 : Matrix (Fin a) (Fin c) F)
      (z.1,10+z.2)
  else (#[],10)


theorem copyIn_spec (a b : ℕ) (A : Array (Array F)) :
    (copyIn a b A).grid = arrayGrid a b A ∧ (copyIn a b A).steps = 2+a*(5+b*7) := by
  constructor
  · ext i j
    simp only [copyIn,table_apply,arrayGrid,Matrix.of_apply]
  · simp [copyIn,arrayCell,Finset.sum_const,smul_eq_mul]

omit [Field F] in
theorem copyOut_steps (T : Matrix (Fin a) (Fin c) F) :
    (copyOut T).2 = 2+a*(5+c*4) := by
  simp [copyOut,Finset.sum_const,smul_eq_mul]

variable (R : Seed F q k) (hq : 2 ≤ q)

theorem arrayProduct_pos (ha : 0 < a) (hb : 0 < b) (c : ℕ) (A B : Array (Array F)) :
    let z := arrayProduct R hq ((a,b,c),A,B)
    let u := product R hq ha hb (arrayGrid a b A) (arrayGrid b c B)
    z.1 = toRows u.grid ∧
      z.2 = 10+(2+a*(5+b*7))+(2+b*(5+c*7))+u.steps+(2+a*(5+c*4)) := by
  simp only [arrayProduct,dite_eq_left ha,dite_eq_left hb,(copyIn_spec _ _ _).1,
    (copyIn_spec _ _ _).2,copyOut_steps]
  exact ⟨rfl,trivial⟩

theorem arrayProduct_empty (b c : ℕ) (A B : Array (Array F)) :
    arrayProduct R hq ((0,b,c),A,B) = (#[],10) := by
  simp [arrayProduct]

theorem arrayProduct_zero (ha : 0 < a) (c : ℕ) (A B : Array (Array F)) :
    arrayProduct R hq ((a,0,c),A,B) =
      (toRows (0 : Matrix (Fin a) (Fin c) F),10+(2+a*(5+c*4))) := by
  simp [arrayProduct,ha,copyOut_steps]
  rfl

theorem arrayProduct_eq (a b c : ℕ) (A B : Array (Array F)) :
    (arrayProduct R hq ((a,b,c),A,B)).1 =
      toRows (arrayGrid a b A * arrayGrid b c B) := by
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simp [arrayProduct_empty,toRows]
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · rw [arrayProduct_zero R hq ha]
    have eq : arrayGrid a 0 A * arrayGrid 0 c B = 0 := by
      ext i j
      simp [Matrix.mul_apply]
    rw [eq]
  · rw [(arrayProduct_pos R hq ha hb c A B).1]
    exact congrArg toRows ((product_spec R hq ha hb _ _).1.trans
      (Plan.product_eq _ _ _ _ _))

private theorem io_bound (ha : 0 < a) (hb : 0 < b) (c u : ℕ) :
    10+(2+a*(5+b*7))+(2+b*(5+c*7))+u+(2+a*(5+c*4)) ≤ u+48*(a*c+(a+c)*b^2) := by
  have L : b ≤ b^2 := by simpa [sq] using Nat.le_mul_of_pos_left b hb
  have A := Nat.le_mul_of_pos_left (b^2) ha
  have B := Nat.le_mul_of_pos_right a (hb.trans_le L)
  have D := Nat.mul_le_mul_left a L
  have E := Nat.mul_le_mul_right c L
  linarith only [ha,hb,L,A,B,D,E,Nat.zero_le (a*c),Nat.zero_le (c*b^2)]

theorem array_uniform (F : Type) [Field F] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Seed F q k) (C : ℝ), 0 < C ∧
      ∀ a b c r : ℕ, 0 < a → 0 < b → b^2 ≤ r →
        ∀ A B : Array (Array F),
          let z := arrayProduct R hq ((a,b,c),A,B)
          z.1 = toRows (arrayGrid a b A * arrayGrid b c B) ∧
            (z.2:ℝ) ≤ C * (r:ℝ)^δ * Cost.shape a c ((b:ℝ)^2) := by
  obtain ⟨q,k,hq,R,C,hC,h⟩ := product_uniform F hδ
  refine ⟨q,k,hq,R,C+48,by positivity,?_⟩
  intro a b c r ha hb hr A B z
  obtain ⟨_,hs⟩ := arrayProduct_pos R hq ha hb c A B
  have hp := (h a b c r ha hb hr (arrayGrid a b A) (arrayGrid b c B)).2
  refine ⟨arrayProduct_eq R hq a b c A B,(Nat.cast_le.mpr (hs.le.trans (io_bound ha hb c _))).trans ?_⟩
  have hr' : (1:ℝ) ≤ (r:ℝ)^δ := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ r by nlinarith)) hδ.le
  have he := mul_le_mul_of_nonneg_right hr'
    (show 0 ≤ Cost.shape a c ((b:ℝ)^2) by unfold Cost.shape; positivity)
  unfold Cost.shape at he hp ⊢
  push_cast
  linarith only [he,hp]
end UMP.Rect.Scalar.Tile
