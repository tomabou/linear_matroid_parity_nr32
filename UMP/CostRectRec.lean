import UMP.CostRectScalar
import UMP.RectPad

/-! # A scalar evaluation derivation for a fixed tensor program

Counts of the child calls are restricted to exactly one execution for
each selected tensor summand. Metadata at a node consists of the two
current side lengths and the remaining depth, so decreasing the depth
takes two exact index divisions, a subtraction and the termination test.
The extra units account for setting up and ending the child loop.
-/

namespace UMP.Rect.Scalar
open Finset
variable {F : Type} [CommRing F] {q k m l : ℕ}

def tensor (R : Seed F q k) : (n : ℕ) →
    Matrix (Wide q n) (Thin q n) F → Matrix (Thin q n) (Wide q n) F →
    Result F ((q^2)^n)
  | 0, X, Y =>
    let z : Built F 1 1 := collect fun i j =>
      .mul (.read X (.var i) (.var 0)) (.read Y (.var 0) (.var j))
    ⟨z.grid,z.steps+1⟩
  | n+1, X, Y =>
    let children := Vector.ofFn fun t : Fin k =>
      let a := left R t X
      let b := right R t Y
      let z := tensor R n a.grid b.grid
      (⟨z.value,a.steps+b.steps+z.work+3⟩ : Result F ((q^2)^n))
    let z := decode R children
    ⟨z.grid,6 + (∑ t, (children.get t).work) + z.steps⟩

private theorem local_bound {w l W : ℕ} (q k : ℕ)
    (hw : 1 ≤ w) (hl : 1 ≤ l) (hW : 1 ≤ W) :
    6 + k * (2+w*(5+l*(2+q^3*12+3)) + (2+l*(5+w*(2+q^3*12+3))) + 3) +
        (2+W*(5+W*(2+k*11+3))) ≤
      2*(2*k*(w*l)*(12*(q^3+1)) + W^2*(12*(k+1)) + 12*(k+1)) := by
  have ha : w ≤ w*l := Nat.le_mul_of_pos_right _ hl
  have hb : l ≤ w*l := Nat.le_mul_of_pos_left _ hw
  have hc : W ≤ W^2 := by simpa [sq] using Nat.le_mul_of_pos_left W hW
  nlinarith only [Nat.mul_le_mul_left k ha, Nat.mul_le_mul_left k hb, hc,
    Nat.zero_le k, Nat.zero_le (k*w*l), Nat.zero_le (k*w*l*q^3), Nat.zero_le (W^2*k),
    Nat.zero_le (W^2)]

theorem tensor_spec (R : Seed F q k) (hq : 2 ≤ q) (n : ℕ)
    (X : Matrix (Wide q n) (Thin q n) F) (Y : Matrix (Thin q n) (Wide q n) F) :
    (tensor R n X Y).value = (evaluate R n X Y).value ∧
    (tensor R n X Y).work ≤ 2 * recurrence q k n := by
  induction n with
  | zero =>
    constructor
    · rfl
    · simp [tensor,collect,Expr.run,Ix.run,recurrence]
  | succ n ih =>
    constructor
    · ext i j
      simp only [tensor,decode,collect,table_apply,Expr.run,Ix.run,vec_get,
        fun X Y => (ih X Y).1, evaluate]
      rfl
    · let w := (q^2)^n
      let h := q^n
      let d := (q^2)^(n+1)
      let a := 2+w*(5+h*(2+q^3*12+3))
      let b := 2+h*(5+w*(2+q^3*12+3))
      let o := 2+d*(5+d*(2+k*11+3))
      rw [tensor]
      simp only [vec_get,left_steps,right_steps,decode_steps]
      have hp : 0 < q := by omega
      have hn : 6 + k*(a+b+3) + o ≤ 2*nodeWork q k n :=
        local_bound q k (by unfold w; exact Nat.one_le_iff_ne_zero.mpr (by positivity)) (by unfold h; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
          (by unfold d; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
      calc
        _ ≤ 6 + (∑ _ : Fin k, (a+b+2*recurrence q k n+3)) + o := by
          apply Nat.add_le_add_right
          apply Nat.add_le_add_left
          exact sum_le_sum fun t _ => Nat.add_le_add_right
            (Nat.add_le_add_left ((ih _ _).2) _) _
        _ = 6 + k*(a+b+3) + o + 2*(k*recurrence q k n) := by
          simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
          ring
        _ ≤ _ := by rw [recurrence,Nat.mul_add 2 (nodeWork q k n)]; exact Nat.add_le_add_right hn _

/-- A loop to find the first fitting power. Inputs are fuel, current
depth and outer/inner dimensions. The dimensions and depth are carried
forward, never recomputed from a power at every probe. -/
def sizeLoop (q m : ℕ) : ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ) × ℕ
  | 0,i,w,h => ((i,w,h),1)
  | fuel+1,i,w,h =>
    if m ≤ w then ((i,w,h),2)
    else
      let z := sizeLoop q m fuel (i+1) (w*(q^2)) (h*q)
      (z.1,z.2+6)

theorem sizeLoop_spec (hq : 2 ≤ q) (m fuel i : ℕ)
    (ha : i ≤ Nat.clog (q^2) m) (hb : Nat.clog (q^2) m ≤ i+fuel) :
    let n := Nat.clog (q^2) m
    let z := sizeLoop q m fuel i ((q^2)^i) (q^i)
    z.1 = (n,(q^2)^n,q^n) ∧ z.2 ≤ 2 + 6*(n-i) := by
  induction fuel generalizing i with
  | zero =>
    have e : Nat.clog (q^2) m = i := by omega
    simp [sizeLoop,e]
  | succ f ih =>
    dsimp only
    rw [sizeLoop]
    split
    · rename_i h
      have e := le_antisymm (Nat.clog_le_of_le_pow h) ha
      simp [e]
    · rename_i h
      have hd := (Nat.lt_clog_iff_pow_lt (by nlinarith : 1 < q^2)).mpr (lt_of_not_ge h)
      obtain ⟨e,c⟩ := ih (i+1) hd (by omega)
      rw [pow_succ (q^2) i,pow_succ q i] at e c
      exact ⟨e,by dsimp only; omega⟩

theorem shape (hq : 2 ≤ q) (m : ℕ) :
    let n := Nat.clog (q^2) m
    let z := sizeLoop q m m 0 1 1
    z.1 = (n,(q^2)^n,q^n) ∧ z.2 ≤ 2 + 6*m := by
  have h : Nat.clog (q^2) m ≤ m :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by nlinarith : 1 < q^2)).le
  obtain ⟨e,c⟩ := sizeLoop_spec hq m m 0 (Nat.zero_le _) (by omega)
  simp only [pow_zero, Nat.sub_zero] at e c
  exact ⟨e,c.trans (by omega)⟩

def extend (w h : ℕ) (X : Matrix (Fin m) (Fin l) F) : Built F w h :=
  collect fun i j => .padded X i j

theorem extend_spec (w h : ℕ) (X : Matrix (Fin m) (Fin l) F) :
    (extend w h X).grid = pad w h X ∧ (extend w h X).steps ≤ 2 + w*(5 + h*6) := by
  constructor
  · ext i j
    simp only [pad,table_apply,extend,collect,Expr.run]
    split_ifs <;> rfl
  · apply collect_cost
    intro i j
    simp only [Expr.run]
    split_ifs <;> simp

end UMP.Rect.Scalar
