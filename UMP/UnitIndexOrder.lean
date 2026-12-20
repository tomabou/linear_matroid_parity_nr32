import UMP.UnitIndexTable
import UMP.UnitUnique

/-! # First and last occurrences in one backwards pass -/

namespace UMP.UnitCost.DirectIndex
open UnitSearch UnitWall Sparse
set_option synthInstance.maxSize 4096
variable {K X Y F : Type} [Field F] [DecidableEq F] {n r N m : ℕ} (A : PairMatrix F r n)


variable [DecidableEq K] (f : X → K)

def number (l : List X) (k : K) : ℕ :=
  (ranks (l.map f)).get (fun _ => 0) k

theorem nil (k : K) : number f [] k = 0 := by
  simp [number,ranks,UnitWall.empty,Scratch.empty_get]

theorem cons (x : X) (l : List X) (k : K) :
    number f (x::l) k = if k = f x then l.length+1 else number f l k := by
  simp only [number,List.map_cons,ranks,Scratch.write_get,Function.update_apply,
    ranks_size,List.length_map]

theorem missing (l : List X) (k : K) :
    (UnitWall.unique f l).1.get (fun _ => false) k = true ↔ number f l k ≠ 0 := by
  induction l with
  | nil => simp [UnitWall.unique,UnitWall.empty,Scratch.empty_get,nil]
  | cons x l ih =>
    rw [UnitWall.unique,cons]
    by_cases e : k = f x
    · subst k
      split
      · next h => simp [h]
      · simp [Scratch.write_get]
    · split
      · simp [ih]
      · simp [Scratch.write_get,e,ih]

theorem latest (x : X) (l : List X) :
    (UnitWall.unique f (x::l)).2 =
      if number f l (f x) = 0 then x::(UnitWall.unique f l).2 else (UnitWall.unique f l).2 := by
  simp only [UnitWall.unique,missing]
  by_cases h : number f l (f x) = 0 <;> simp [h]

theorem first (l : List X) (k : K) :
    UnitWall.indexed f l k = if number f l k = 0 then none
      else l[l.length - number f l k]? := by
  induction l with
  | nil => simp [UnitWall.indexed_eq,nil]
  | cons x l ih =>
    rw [UnitWall.indexed_eq,List.find?_cons,cons,List.length_cons]
    rw [UnitWall.indexed_eq] at ih
    by_cases e : k = f x
    · simp [e]
    have le : number f l k ≤ l.length := by
      simpa only [number,List.length_map] using ranks_bound (l.map f) k
    simp only [ite_eq_right e,decide_eq_false (Ne.symm e),ih]
    rw [show l.length+1-number f l k = (l.length-number f l k)+1 by omega]
    simp


end UMP.UnitCost.DirectIndex
