import UMP.CoverSeparateCore

/-!
# Counted row probes for component merging

Each invocation of the hyperedge predicate on a vertex contributes one
unit. The search in a block stops as soon as the block is touched.
-/

namespace UMP.Cover.Separate

variable {X : Type} (p : X → Bool)

def seek : List X → Option X × ℕ
  | [] => (none,0)
  | x :: xs =>
    if p x then (some x,1) else
      let t := seek xs
      (t.1,t.2 + 1)

theorem seek_eq (xs : List X) : (seek p xs).1 = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : p x <;> simp [seek,e,ih]

theorem seek_le (xs : List X) : (seek p xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases e : p x <;> simp [seek,e,ih]

def divide : List (List X) → (List (List X) × List (List X)) × ℕ
  | [] => (([],[]),0)
  | B :: P =>
    let q := seek p B
    let d := divide P
    let sides := if B.isEmpty || q.1.isSome then (B :: d.1.1,d.1.2)
      else (d.1.1,B :: d.1.2)
    (sides,q.2 + d.2)

theorem divide_eq (P : List (List X)) :
    (divide p P).1 = P.partition (touched p) := by
  induction P with
  | nil => rfl
  | cons B P ih =>
    simp only [divide,seek_eq,List.isSome_find?,ih]
    rw [List.partition_eq_filter_filter,List.partition_eq_filter_filter]
    rw [show (B.isEmpty || B.any p) = touched p B from rfl]
    cases e : touched p B <;>
      simp [Function.comp_def,e]

theorem divide_le (P : List (List X)) :
    (divide p P).2 ≤ P.flatten.length := by
  induction P with
  | nil => exact le_rfl
  | cons B P ih =>
    rw [List.flatten_cons,List.length_append]
    exact Nat.add_le_add (seek_le p B) ih

def countedMerge (P : List (List X)) : List (List X) × ℕ :=
  let d := divide p P
  (d.1.1.flatten :: d.1.2,d.2)

theorem countedMerge_eq (P : List (List X)) :
    (countedMerge p P).1 = merge p P := by
  simp only [countedMerge,merge,divide_eq]

theorem countedMerge_le (P : List (List X)) :
    (countedMerge p P).2 ≤ P.flatten.length := divide_le _ _

/-- The tail of any merge contains only nonempty blocks. -/
theorem merge_length (P : List (List X)) :
    (merge p P).length ≤ P.flatten.length + 1 := by
  have aux (Q : List (List X)) : (Q.filter fun B => !touched p B).length ≤ Q.flatten.length := by
    induction Q with
    | nil => exact le_rfl
    | cons B Q ih =>
      cases B with
      | nil => simpa [touched] using ih
      | cons x xs =>
        rw [List.filter_cons,List.flatten_cons,List.length_append,List.length_cons]
        split
        · rw [List.length_cons]
          omega
        · omega
  rw [merge_eq,List.length_cons]
  exact Nat.succ_le_succ (aux P)

end UMP.Cover.Separate
