import UMP.UnitThreeSlots

/-! # In-place mark and class arrays for the two nested comparisons

The arrays in this refinement have physical sizes, so unused IDs can
exist even when the corresponding logical type is empty. The class
array is updated in place. The mark array can contain arbitrary values
on entry. No copy of either array is necessary.
-/
namespace UMP.Dictionary.Three.Batch.Indexed
open Root.UnitStep.Stack.ScanCost

variable {R : Type} [DecidableEq R] {m : ℕ} (k : R → Fin m)

def readClasses (C : Vector (Option R) m) (x : R) := (atKey k C x).getD x

theorem setClass (inj : Function.Injective k) (C : Vector (Option R) m) (x y : R) :
    readClasses k (C.set (k x).val (some y)) = Function.update (readClasses k C) x y := by
  funext i
  by_cases h : i = x
  · subst i; simp [readClasses,write_atKey k inj]
  · simp [readClasses,write_atKey k inj,h]

def clearInPlace (ρ : R) (M : Vector Bool m) : List R → Vector Bool m × ℕ
  | [] => (M,1)
  | i::is =>
    let z := clearInPlace ρ M is
    (z.1.set (k i).val (decide (i = ρ)),1+1+1+1+1+z.2)

theorem clearInPlace_eq (inj : Function.Injective k) (ρ : R) (M : Vector Bool m)
    (xs : List R) :
    let z := clearInPlace k ρ M xs
    (atKey k z.1,z.2) = clear (atKey k M) ρ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [clear,← ih]
    simp [clearInPlace,write_atKey k inj]

/-- The actual list covers the whole logical type. Thus no branch of the
comparison can observe a value left in scratch by an earlier call. -/
theorem clearInPlace_spec (inj : Function.Injective k) (ρ : R) (M : Vector Bool m)
    (xs : List R) (all : ∀ i, i ∈ xs) :
    let z := clearInPlace k ρ M xs
    (atKey k z.1,z.2) = clear (fun _ => false) ρ xs := by
  dsimp only
  rw [clearInPlace_eq k inj]
  exact Prod.ext ((clear_spec _ ρ xs all).1.trans (clear_spec _ ρ xs all).1.symm)
    ((clear_spec _ ρ xs all).2.trans (clear_spec _ ρ xs all).2.symm)

/-- On a failed child the parent writes only two mark entries. The
previous representative is evaluated before either write. -/
theorem doubleMark (inj : Function.Injective k) (M : Vector Bool m)
    (C : Vector (Option R) m) (e f : R) :
    let a := readClasses k C
    atKey k ((M.set (k (a e)).val true).set (k (a f)).val true) =
      Function.update (Function.update (atKey k M) (a e) true) (a f) true := by
  simp only [write_atKey k inj]

def flushInPlace (C : Vector (Option R) m) (M : Vector Bool m) (ρ : R) :
    List R → Vector (Option R) m × ℕ
  | [] => (C,1)
  | i::is =>
    let z := flushInPlace C M ρ is
    let u := readClasses k z.1 i
    let t := if atKey k M u then ρ else u
    (z.1.set (k i).val (some t),1+1+1+1+1+1+1+z.2)

private theorem leftAlone (C : R → R) (M : R → Bool) (ρ x : R) (xs : List R)
    (h : x ∉ xs) : (flush C M ρ xs).1 x = C x := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.mem_cons,not_or] at h
    simp [flush,h.1,ih h.2]

theorem flushInPlace_eq (inj : Function.Injective k) (C : Vector (Option R) m)
    (M : Vector Bool m) (ρ : R) (xs : List R) (nd : xs.Nodup) :
    let z := flushInPlace k C M ρ xs
    (readClasses k z.1,z.2) = flush (readClasses k C) (atKey k M) ρ xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    have info := ih tail
    have h := leftAlone (readClasses k C) (atKey k M) ρ i xs ne
    rw [← info] at h
    dsimp only at h
    rw [flush,← info]
    simp only [flushInPlace,setClass k inj,h]
    rfl

open Root.UnitStep.Stack
variable {F J : Type} [Field F] [DecidableEq F] (j : J → Fin m)
    (B : Buffer R J F) (live : R → Bool) (old : Vector (List R) m)

def renewInPlace : List J → Vector (List R) m × ℕ
  | [] => (old,1)
  | v::ys =>
    let a := renewInPlace ys
    let z := probe B live v (load j a.1 v)
    (a.1.set (j v).val z.1,1+1+1+1+z.2+1+1+1+a.2)

omit [DecidableEq R] in
private theorem cursor_untouched (inj : Function.Injective j) (v : J) (ys : List J)
    (h : v ∉ ys) : load j (renew j B live old ys).1 v = load j old v := by
  induction ys with
  | nil => rfl
  | cons w ys ih =>
    simp only [List.mem_cons,not_or] at h
    have ne : (j w).val ≠ (j v).val := fun e => h.1 (inj (Fin.ext e.symm))
    simpa [renew,load,ne,Ne.symm ne] using ih h.2

omit [DecidableEq R] in
/-- Each scan reads directly from the same array into which it writes. -/
theorem renewInPlace_eq (inj : Function.Injective j) (ys : List J)
    (nd : ys.Nodup) : renewInPlace j B live old ys = renew j B live old ys := by
  induction ys with
  | nil => rfl
  | cons v ys ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    rw [renewInPlace,renew,ih tail]
    simp only [cursor_untouched j B live old inj v ys ne]

variable {n r : ℕ}

/-- The two orders used by the comparisons have no repeated IDs. -/
theorem nodup_orders (s : Selection n) (Z : Finset (Fin r)) :
    (orders s Z).1.fresh.Nodup ∧ (orders s Z).1.single.Nodup ∧
      (orders s Z).1.old.Nodup := by
  rw [(orders_spec s Z).1]
  simp [unused,roots,(pairs_spec s).1]

end UMP.Dictionary.Three.Batch.Indexed
