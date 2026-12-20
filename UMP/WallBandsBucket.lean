import UMP.Problem

/-! # Splitting one physical wall stream by test grade

Three arrays per wall suffice to retrieve the positions and the directed
coefficient descriptors of each grade. The filter equations describe the
contents of a bucket. They are not evaluated in the length loop.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
open Finset

namespace Buckets
variable {α : Type} (key : α → ℕ)

/-- A single scatter, including the case of zero available buckets. -/
def put (x : α) (q : Array (List α)) : Array (List α) :=
  if h : key x < q.size then q.set (key x) (x :: q[key x]) h else q

def build (l : ℕ) (xs : List α) := xs.foldr (put key) (Array.replicate l [])

theorem size (l : ℕ) (xs : List α) : (build key l xs).size = l := by
  induction xs with
  | nil => simp [build]
  | cons x xs ih =>
    change (put key x (build key l xs)).size = l
    unfold put
    split <;> simp [ih]

theorem lookup (l i : ℕ) (hi : i < l) (xs : List α) :
    (build key l xs)[i]?.getD [] = xs.filter (fun x => key x == i) := by
  induction xs with
  | nil => simp [build,hi]
  | cons x xs ih =>
    change (put key x (build key l xs))[i]?.getD [] = _
    rw [List.filter_cons,← ih,put]
    by_cases eq : key x = i
    · rw [dite_eq_left (by rw [size,eq]; exact hi),Array.getElem?_set]
      simp [eq,Array.getElem?_eq_getElem (show i < (build key l xs).size by rwa [size])]
    · split
      · rw [Array.getElem?_set]
        simp [eq]
      · simp [eq]

theorem total (l : ℕ) (xs : List α) :
    (∑ i ∈ range l, ((build key l xs)[i]?.getD []).length) ≤ xs.length := by
  have formula (xs : List α) :
      (∑ i ∈ range l, ((build key l xs)[i]?.getD []).length) =
        ∑ i ∈ range l, (xs.filter fun x => key x == i).length :=
    sum_congr rfl fun i m => congrArg List.length (lookup key l i (mem_range.mp m) xs)
  rw [formula]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have add (i : ℕ) : ((x :: xs).filter (fun z => key z == i)).length =
        (xs.filter (fun z => key z == i)).length + if key x = i then 1 else 0 := by
      by_cases e : key x = i <;> simp [e]
    simp only [add,sum_add_distrib,sum_ite_eq,List.length_cons]
    split <;> omega

/-- Exactly the grades p+1 through p+l. Other grades map past the end. -/
def idx (p l g : ℕ) := if p < g then g - p - 1 else l

theorem idx_eq {p l g i : ℕ} (hi : i < l) :
    idx p l g = i ↔ g = p + (i+1) := by
  unfold idx
  split <;> omega

end Buckets
end UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
