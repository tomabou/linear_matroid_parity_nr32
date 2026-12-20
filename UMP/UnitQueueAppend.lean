import UMP.UnitQueueLevels

/-! # Indexed row replacement and the amortized price of one enqueue -/
namespace UMP.UnitSearch.Queues
variable {V X : Type}

open Finset
variable (b : Levels V)


theorem row_put {i : ℕ} (lt : i < b.used) (xs : Buffer V) (j : ℕ) :
    row (b.put i xs) j = if j = i then xs else row b j := by
  rw [row,b.peek_put xs lt j]
  split <;> rfl

theorem credit_put {i : ℕ} (lt : i < b.used) (xs : Buffer V) :
    credit (b.put i xs)+(row b i).credit = credit b+xs.credit := by
  have e : (∑ j ∈ range b.used, ((row (b.put i xs) j).credit+
      (if j = i then (row b i).credit else 0))) =
      ∑ j ∈ range b.used, ((row b j).credit+(if j = i then xs.credit else 0)) := by
    apply sum_congr rfl
    intro j _
    rw [row_put b lt]
    by_cases h : j = i <;> simp [h,Nat.add_comm]
  simp only [sum_add_distrib,sum_ite_eq',mem_range,lt,ite_true] at e
  rw [credit,credit,(b.put_price i xs).1,(b.put_price i xs).2]
  omega

def append (b : Levels V) (i : ℕ) (x : V) :=
  let d := ensure b i
  let t := (row d.1 i).push x
  (d.1.put i t.1,d.2+t.2+21)

theorem append_eq (i : ℕ) (x : V) (j : ℕ) :
    row (append b i x).1 j =
      if j = i then ((row b i).push x).1 else row b j := by
  obtain ⟨e,l,_⟩ := ensure_eq b i
  dsimp only [append]
  rw [row_put _ l,e]

theorem append_le (i : ℕ) (x : V) :
    (append b i x).2+credit (append b i x).1 ≤ 90+36*i+credit b := by
  let d := (ensure b i).1
  obtain ⟨_,l,w⟩ := ensure_eq b i
  have c := (row d i).push_price x
  have z := credit_put d l ((row d i).push x).1
  dsimp only [append]
  dsimp only [d] at c z
  omega

end UMP.UnitSearch.Queues
