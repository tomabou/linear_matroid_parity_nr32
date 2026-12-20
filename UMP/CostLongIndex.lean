import UMP.CostSets
import UMP.PanelsOrdered

/-! # Direct row and column addresses for dictionary panels

For a list with an injection into a finite interval, build the inverse
index by a reverse traversal. Each write gives precedence to the
leftmost occurrence. An absent key maps to the length of the list.
-/

namespace UMP.Panels.Exec.Buffering
open Dictionary CostSets CostSets.Op

variable {n r m : ℕ} {I : Type} {s : Selection n} {Z : Finset (Fin r)}

private def emptyIndex (sentinel : ℕ) : (m : ℕ) → Vector ℕ m × Trace
  | 0 => (#v[], [test])
  | m+1 =>
    let a := emptyIndex sentinel m
    (a.1.push sentinel, test :: step :: write :: a.2)

private theorem emptyIndex_spec (sentinel m : ℕ) :
    (emptyIndex sentinel m).1 = Vector.replicate m sentinel ∧
    (emptyIndex sentinel m).2.length = 3*m+1 := by
  induction m with
  | zero => simp [emptyIndex]
  | succ m ih =>
    simp only [emptyIndex, ih.1, List.length_cons, ih.2]
    constructor
    · ext i h
      rw [Vector.getElem_push]
      split <;> simp
    · omega

/-- The steps include the tests and arithmetic to compute a physical key,
plus the head read, the increment, and the final vector write. -/
private def writeIndex (key : I → Fin m) (sentinel : ℕ) :
    List I → ℕ → Vector ℕ m × Trace
  | [],_ =>
    let a := emptyIndex sentinel m
    (a.1, test :: a.2)
  | i :: xs,j =>
    let a := writeIndex key sentinel xs (j+1)
    (a.1.set (key i).val j,
      test :: read :: step :: test :: step :: test :: step :: step :: step :: write :: a.2)

private theorem writeIndex_count (key : I → Fin m) (sentinel : ℕ) (xs : List I) (j : ℕ) :
    (writeIndex key sentinel xs j).2.length = 3*m+10*xs.length+2 := by
  induction xs generalizing j with
  | nil => simp [writeIndex,(emptyIndex_spec sentinel m).2,Nat.add_assoc]
  | cons i xs ih =>
    simp only [writeIndex,List.length_cons,ih]
    omega

private theorem writeIndex_get [DecidableEq I] (key : I → Fin m)
    (inj : Function.Injective key) (sentinel : ℕ) (xs : List I) (j : ℕ)
    (hj : sentinel = j + xs.length) (i : I) :
    (writeIndex key sentinel xs j).1[(key i).val] = j + xs.idxOf i := by
  induction xs generalizing j with
  | nil => simp [writeIndex, (emptyIndex_spec j m).1,hj]
  | cons x xs ih =>
    rw [writeIndex]
    by_cases hx : i = x
    · subst x
      simp
    · have hkey : (key x).val ≠ (key i).val := fun h => hx (inj (Fin.ext h.symm))
      have hlen : sentinel = j+1 + xs.length := by rw [List.length_cons] at hj; omega
      simp only [Vector.getElem_set,ite_eq_right hkey, ih _ hlen, List.idxOf_cons_ne xs (Ne.symm hx)]
      omega

def makeIndex (key : I → Fin m) (xs : List I) : (I → ℕ) × ℕ :=
  let a := writeIndex key xs.length xs 0
  (fun i => a.1[(key i).val],a.2.length)

theorem makeIndex_spec [DecidableEq I] (key : I → Fin m) (inj : Function.Injective key)
    (xs : List I) : (makeIndex key xs).1 = (fun i => xs.idxOf i) ∧
      (makeIndex key xs).2 = 3*m+10*xs.length+2 := by
  refine ⟨?_,writeIndex_count _ _ _ _⟩
  funext i
  simpa only [makeIndex, Nat.zero_add] using writeIndex_get key inj xs.length xs 0 (by simp) i

def colKey (j : Fin n × Bool) : Fin (2*n) :=
  ⟨2*j.1.val + (if j.2 then 1 else 0),by split <;> omega⟩

theorem colKey_injective : Function.Injective (@colKey n) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  have h := congrArg Fin.val eq
  cases b <;> cases c <;> simp [colKey] at h ⊢ <;> omega

def rowKey : Index s Z → Fin (2*n+r)
  | .inl p => ⟨(colKey (p.1.val,p.2)).val,by have := (colKey (p.1.val,p.2)).isLt; omega⟩
  | .inr z => ⟨2*n+z.val.val,by omega⟩

theorem rowKey_injective : Function.Injective (@rowKey n r s Z) := by
  rintro (⟨i,b⟩ | z) (⟨j,c⟩ | w) eq <;> have h := congrArg Fin.val eq
  · have h' : (i.val,b) = (j.val,c) := colKey_injective (Fin.ext h)
    simp only [Prod.mk.injEq] at h'
    rw [Subtype.ext h'.1,h'.2]
  · simp only [rowKey] at h
    omega
  · simp only [rowKey] at h
    omega
  · simp only [rowKey] at h
    exact congrArg Sum.inr (Subtype.ext (Fin.ext (by omega)))

end UMP.Panels.Exec.Buffering
