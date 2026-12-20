import UMP.UnitModel

/-!
# Costed loops with isolated mutable arrays

A local array is copied only on entry. The loop passes its current control
state and arrays to the body by reference. The next state is a bundle of
scalars, with one update per array and an optional early exit. All reads
in an iteration precede all writes. The body cannot return a reference to
a previous array through either the control state or a cell.
-/
namespace UMP.UnitCost
variable {F S A D : Type}

theorem Local.copy_value (b : Local F A D) (a : A) : (b.copy a).1 = a := by
  induction b with
  | array _ => simp [Local.copy,Array.ofFn_getElem]
  | bundle _ _ h k => simp [Local.copy,h,k]

theorem stopping_append (p : ℕ → S → (S × Bool) × ℕ)
    (next : ∀ i s, (p i s).1.2 = false)
    (xs : List ℕ) (i : ℕ) (s : S) :
    let a := stopping p xs s
    let z := p i a.1
    stopping p (xs ++ [i]) s = (z.1.1, a.2 + (z.2+3)) := by
  induction xs generalizing s with
  | nil =>
    simp only [List.nil_append,stopping,next,Bool.false_eq_true,↓reduceIte]
    congr 1
    omega
  | cons j js ih =>
    simp only [List.cons_append,stopping,next,Bool.false_eq_true,↓reduceIte,ih,Nat.add_assoc]

/-- Bounds all iterations up to *and including* the first stop. -/
theorem stopping_le (p : ℕ → S → (S × Bool) × ℕ)
    (c : ℕ) (cost : ∀ i s, (p i s).2 ≤ c) (l : List ℕ) (s : S) :
    (stopping p l s).2 ≤ 1 + l.length * (c+3) := by
  induction l generalizing s with
  | nil => simp [stopping]
  | cons i l h =>
    have := cost i s
    have k := h (p i s).1.1
    simp only [List.length_cons,Nat.succ_mul,stopping]
    split <;> dsimp <;> omega

section Loop
variable [Field F] [DecidableEq F] {r n : ℕ} {X : Type}
    (M : PairMatrix F r n) (ctrl : Plain F S) (b : Local F A D)
    (bound : Code F X ℕ) (init : Code F X S) (tables : Code F X A)
    (body : Code F ((X × ℕ) × S × A) ((S × Bool) × D)) (x : X)

theorem drive_spec :
    let m := bound.run M x
    let a := init.run M x
    let t := tables.run M x
    let c := b.copy t.1
    let z := stopping (b.step fun i w => body.run M ((x,i),w)) (List.range m.1) (a.1,t.1)
    (Code.drive ctrl b bound init tables body).run M x =
      (z.1,m.2+a.2+t.2+c.2+2+z.2) := by
  simp only [Code.run,Local.copy_value]

end Loop
end UMP.UnitCost
