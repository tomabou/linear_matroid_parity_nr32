import UMP.UnitColumn
import UMP.WallBandsBucket

/-! # Column storage from addressed records

Packets use validated sparse columns. A row is listed once, in reverse
order of first occurrence. All stores, including repeated and zero
writes, are processed individually by the column builder.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
open Finset

structure Store (v : ℕ) (F : Type) where
  col : Fin v
  row : ℕ
  value : F

namespace Store
variable {v : ℕ} {F : Type}

def entry (w : Store v F) := (w.row,w.value)

def column (xs : List (Store v F)) : UnitColumn F :=
  UnitColumn.ofList (xs.map entry)

/-- First group the writes by physical column, then form the map of each
column once. The result is an array lookup, not a scan over all writes. -/
@[macro_inline] def pack (xs : List (Store v F)) : Fin v → UnitColumn F :=
  let a := (Buckets.build (fun x => x.col.val) v xs).map column
  fun i => a[i.val]?.getD ∅

theorem pack_eq (xs : List (Store v F)) (i : Fin v) :
    pack xs i = column (xs.filter (fun x => x.col.val == i.val)) := by
  let key := fun x : Store v F => x.col.val
  have lim : i.val < (Buckets.build key v xs).size := by rw [Buckets.size]; exact i.isLt
  have e := Buckets.lookup key v i.val i.isLt xs
  change ((Buckets.build key v xs).map column)[i.val]?.getD ∅ =
    column (xs.filter (fun x => key x == i.val))
  rw [← e,Array.getElem?_map,Array.getElem?_eq_getElem lim]
  rfl

/-- A unique write within its column is read back exactly. -/
theorem read {xs : List (Store v F)} {x : Store v F} (m : x ∈ xs)
    (nd : ((xs.filter fun y => y.col.val == x.col.val).map Store.row).Nodup) :
    (pack xs x.col)[x.row]? = some x.value := by
  rw [pack_eq,column]
  apply UnitColumn.getElem?_ofList_of_mem (k := x.row) (by simp)
  · rw [List.pairwise_map]
    rw [List.Nodup,List.pairwise_map] at nd
    simpa [entry] using nd
  · exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨m,by simp⟩,rfl⟩

theorem footprint (xs : List (Store v F)) :
    (∑ i, (pack xs i).keys.length) ≤ xs.length := by
  have h := Buckets.total (fun x : Store v F => x.col.val) v xs
  rw [← Fin.sum_univ_eq_sum_range] at h
  refine le_trans (sum_le_sum ?_) h
  intro i _
  rw [pack_eq,Buckets.lookup _ _ _ i.isLt,UnitColumn.length_keys,column]
  exact UnitColumn.size_ofList_le.trans (List.length_map _).le

end Store

/-- A numerical descriptor can feed both row classes, reached and
unreached, but not an unbounded number of physical copies. -/
abbrev Copies (α : Type) := Option α × Option α

def Copies.list {α : Type} (c : Copies α) := c.1.toList ++ c.2.toList

def dispatch {α β : Type} (dest : α → Copies β) (unit : Option β) (xs : List α) :=
  unit.toList ++ xs.flatMap (fun x => Copies.list (dest x))

theorem dispatch_le {α β : Type} (dest : α → Copies β) (unit : Option β) (xs : List α) :
    (dispatch dest unit xs).length ≤ 1 + 2 * xs.length := by
  rw [dispatch,List.length_append]
  apply Nat.add_le_add (by cases unit <;> simp)
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head : (Copies.list (dest x)).length ≤ 2 := by
      generalize dest x = z
      rcases z with ⟨_|u,_|v⟩ <;> simp [Copies.list]
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

end UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
