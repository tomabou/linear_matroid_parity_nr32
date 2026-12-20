import UMP.RectCore

/-!
# Scalar programs for the three linear maps in rectangular multiplication

Each expression denotes one field element. There is no "charge", constant
field-valued oracle, whole-column read, vector equality or matrix product
in this language. Loops range over canonical, ordered finite intervals.
The product loops below are flattened with an index quotient and remainder.
The sums in the interpreter denote a left-to-right accumulation into zero.

Indices of the fixed small coefficient tensors and loop variables are
available directly. Joining two indices uses multiplication and addition,
splitting uses quotient or remainder. Materialized scalar tables use
two-dimensional indexing; tables of child results have one extra lookup.
A test, increment, reference write, scalar read, field operation, and scalar
write each cost one. Passing a table passes a reference.
-/

namespace UMP.Rect.Scalar
open Finset
variable {F : Type} [CommRing F] {q k m l n : ℕ}

/-- A computed index or a loop variable. No encoding of vectors into indices. -/
inductive Ix : ℕ → Type
  | var {s} : Fin s → Ix s
  | combine {s d} : Fin s → Fin d → Ix (s*d)
  | upper {s d} : Fin (s*d) → Ix s
  | lower {s d} : Fin (s*d) → Ix d
  | glue {s d} : Fin s → Fin (s^d) → Ix (s^(d+1))
  | major {s d} : Fin (s^(d+1)) → Ix s
  | minor {s d} : Fin (s^(d+1)) → Ix (s^d)

def Ix.run {s} : Ix s → Fin s × ℕ
  | .var i => (i,0)
  | .combine i j => (finProdFinEquiv (i,j),2)
  | .upper i => ((finProdFinEquiv.symm i).1,1)
  | .lower i => ((finProdFinEquiv.symm i).2,1)
  | .glue i j => (join _ _ (i,j),2)
  | .major i => (((join _ _).symm i).1,1)
  | .minor i => (((join _ _).symm i).2,1)

inductive Expr (F : Type) where
  | read {s d} : Matrix (Fin s) (Fin d) F → Ix s → Ix d → Expr F
  | read3 {b s d} : (Fin b → Fin s → Fin d → F) → Ix b → Ix s → Ix d → Expr F
  | readChild {b s} : Vector (Result F s) b → Ix b → Ix s → Ix s → Expr F
  | mul : Expr F → Expr F → Expr F
  | sum {s} : (Fin s → Expr F) → Expr F
  | sumPair {s d} : (Fin s × Fin d → Expr F) → Expr F
  | padded {s d} : Matrix (Fin s) (Fin d) F → ℕ → ℕ → Expr F

/-- One call per term and one addition per term. Sum loops pay an initial
accumulator, the final test and two control operations per iteration. -/
def Expr.run : Expr F → F × ℕ
  | .read T i j => (T i.run.1 j.run.1, i.run.2 + j.run.2 + 1)
  | .read3 T t i j => (T t.run.1 i.run.1 j.run.1, t.run.2 + i.run.2 + j.run.2 + 1)
  | .readChild T t i j => ((T.get t.run.1).value i.run.1 j.run.1,
      t.run.2 + i.run.2 + j.run.2 + 2)
  | .mul a b => (a.run.1 * b.run.1, a.run.2 + b.run.2 + 1)
  | .sum f => (∑ i, (f i).run.1, 2 + ∑ i, ((f i).run.2 + 3))
  | .sumPair f => (∑ i, (f i).run.1, 2 + ∑ i, ((f i).run.2 + 5))
  | .padded (s := s) (d := d) T i j =>
      if h : i < s then
        if g : j < d then (T ⟨i,h⟩ ⟨j,g⟩,3) else (0,3)
      else (0,2)

structure Built (F : Type) (m l : ℕ) where
  grid : Matrix (Fin m) (Fin l) F
  steps : ℕ

/-- Nested collect, both loop headers, row reference store and scalar stores. -/
def collect (p : Fin m → Fin l → Expr F) : Built F m l :=
  ⟨table (fun i j => (p i j).run.1), 2 + ∑ i, (5 + ∑ j, ((p i j).run.2 + 3))⟩

theorem collect_cost {p : Fin m → Fin l → Expr F} {c : ℕ}
    (h : ∀ i j, (p i j).run.2 ≤ c) :
    (collect p).steps ≤ 2 + m*(5 + l*(c+3)) := by
  calc
    _ ≤ 2 + ∑ _i : Fin m, (5 + ∑ _j : Fin l, (c+3)) := by
      apply Nat.add_le_add_left
      exact sum_le_sum fun i _ => Nat.add_le_add_left (sum_le_sum fun j _ =>
        Nat.add_le_add_right (h i j) _) _
    _ = _ := by simp [sum_const,smul_eq_mul]

theorem collect_exact {p : Fin m → Fin l → Expr F} {c : ℕ}
    (h : ∀ i j, (p i j).run.2 = c) :
    (collect p).steps = 2 + m*(5 + l*(c+3)) := by
  simp [collect,h,sum_const,smul_eq_mul]

def left (R : Seed F q k) (t : Fin k)
    (X : Matrix (Wide q (n+1)) (Thin q (n+1)) F) : Built F ((q^2)^n) (q^n) :=
  collect fun i h => .sumPair fun a : LIdx q =>
    .mul (.read3 (fun u v w => R.left u (v,w)) (.var t) (.var a.1) (.var a.2))
      (.read X (.glue a.1 i) (.glue a.2 h))

def right (R : Seed F q k) (t : Fin k)
    (Y : Matrix (Thin q (n+1)) (Wide q (n+1)) F) : Built F (q^n) ((q^2)^n) :=
  collect fun h j => .sumPair fun a : RIdx q =>
    .mul (.read3 (fun u v w => R.right u (v,w)) (.var t) (.var a.1) (.var a.2))
      (.read Y (.glue a.1 h) (.glue a.2 j))

def decode (R : Seed F q k)
    (T : Vector (Result F ((q^2)^n)) k) : Built F ((q^2)^(n+1)) ((q^2)^(n+1)) :=
  collect fun i j => .sum fun t : Fin k =>
    .mul (.readChild T (.var t) (.minor i) (.minor j))
      (.read3 R.out (.var t) (.major i) (.major j))

theorem left_steps (R : Seed F q k) (t : Fin k)
    (X : Matrix (Wide q (n+1)) (Thin q (n+1)) F) :
    (left R t X).steps = 2 + (q^2)^n * (5 + q^n * (2 + q^3*12 + 3)) := by
  apply collect_exact
  intro i h
  simp only [Expr.run,Ix.run,sum_const,card_univ,Sq,Fintype.card_prod,
    Fintype.card_fin,smul_eq_mul]
  ring

theorem right_steps (R : Seed F q k) (t : Fin k)
    (Y : Matrix (Thin q (n+1)) (Wide q (n+1)) F) :
    (right R t Y).steps = 2 + q^n * (5 + (q^2)^n * (2 + q^3*12 + 3)) := by
  apply collect_exact
  intro h j
  simp only [Expr.run,Ix.run,sum_const,card_univ,Sq,Fintype.card_prod,
    Fintype.card_fin,smul_eq_mul]
  ring

theorem decode_steps (R : Seed F q k)
    (T : Vector (Result F ((q^2)^n)) k) :
    (decode R T).steps = 2 + (q^2)^(n+1) * (5 + (q^2)^(n+1) * (2 + k*11 + 3)) := by
  apply collect_exact
  intro i j
  simp only [Expr.run,Ix.run,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

end UMP.Rect.Scalar
