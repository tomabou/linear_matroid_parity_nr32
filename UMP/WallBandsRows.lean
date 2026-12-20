import UMP.WallBandsColumns

/-! # Constructing the actual sparse row and column lists

Stale or zero keys in a column need not be ignored in the input charge.
Only the nonzero positions in the chosen rectangle are transposed.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
open Finset
variable {v q : ℕ} {F : Type}

abbrev Columns (v : ℕ) (F : Type) := Fin v → UnitColumn F

namespace Columns
variable [Field F] [DecidableEq F] (m : Columns v F) (q : ℕ)

def value (i : Fin q) (x : Fin v) := (m x)[i.val]?.getD 0

def readAt (x : Fin v) (t : ℕ) : Option (Fin q) :=
  if h : t < q then
    if value m q ⟨t,h⟩ x ≠ 0 then some ⟨t,h⟩ else none
  else none

def rows (x : Fin v) := (m x).keys.filterMap (readAt m q x)

theorem readAt_iff (x : Fin v) (i : Fin q) (t : ℕ) :
    readAt m q x t = some i ↔ t = i.val ∧ value m q i x ≠ 0 := by
  unfold readAt
  split
  · next h =>
    by_cases eq : t = i.val
    · subst t
      simp
    · simp [eq,Fin.ext_iff]
  · have := i.isLt
    exact iff_of_false (by simp) (by rintro ⟨rfl,_⟩; omega)

theorem mem_rows (x : Fin v) (i : Fin q) :
    i ∈ rows m q x ↔ value m q i x ≠ 0 := by
  simp only [rows,List.mem_filterMap,readAt_iff,
    UnitColumn.mem_keys]
  constructor
  · rintro ⟨_,_,_,nz⟩
    exact nz
  · intro nz
    refine ⟨i.val,?_,rfl,nz⟩
    by_contra ne
    exact nz (by rw [value,UnitColumn.getElem?_eq_none ne]; rfl)

theorem distinct (x : Fin v) : (rows m q x).Nodup := by
  apply List.Nodup.filterMap _ UnitColumn.nodup_keys
  intro s t i hs ht
  exact ((readAt_iff m q x i s).mp hs).1.trans ((readAt_iff m q x i t).mp ht).1.symm

def entries :=
  (List.finRange v).flatMap fun x => (rows m q x).map fun i => (i,x)

theorem mem_entries (x : Fin v) (i : Fin q) :
    (i,x) ∈ entries m q ↔ value m q i x ≠ 0 := by
  simp [entries,mem_rows]

theorem entries_nodup : (entries m q).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => (distinct m q x).map fun _ _ eq => congrArg Prod.fst eq,?_⟩
  apply (List.nodup_finRange v).imp
  intro x y ne z ma mb
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ma
  obtain ⟨_,_,eq⟩ := List.mem_map.mp mb
  exact ne (congrArg Prod.snd eq.symm)

omit [Field F] [DecidableEq F] in
theorem sum_finRange (g : Fin q → ℕ) :
    ((List.finRange q).map g).sum = ∑ i, g i := by
  have e : (List.finRange q).toFinset = univ := by ext; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange _), e]

theorem columns_le :
    (((List.finRange v).map (fun x => (rows m q x).length)).sum) ≤
      ∑ x, (m x).keys.length := by
  rw [sum_finRange]
  exact sum_le_sum fun _ _ => List.length_filterMap_le _ _

/-- One transpose. Access at a particular row never searches all the
columns of the matrix. -/
def transpose : Fin q → List (Fin v) :=
  let a := (Buckets.build (fun x => x.1.val) q (entries m q)).map (List.map Prod.snd)
  fun i => a[i.val]?.getD []

theorem transpose_eq (i : Fin q) :
    transpose m q i =
      ((entries m q).filter (fun x => x.1.val == i.val)).map Prod.snd := by
  let key := fun x : Fin q × Fin v => x.1.val
  have lim : i.val < (Buckets.build key q (entries m q)).size := by
    rw [Buckets.size]; exact i.isLt
  have e := Buckets.lookup key q i.val i.isLt (entries m q)
  change ((Buckets.build key q (entries m q)).map (List.map Prod.snd))[i.val]?.getD [] =
    ((entries m q).filter (fun x => key x == i.val)).map Prod.snd
  rw [← e, Array.getElem?_map, Array.getElem?_eq_getElem lim]
  rfl

theorem mem_transpose (i : Fin q) (x : Fin v) :
    x ∈ transpose m q i ↔ value m q i x ≠ 0 := by
  rw [transpose_eq,List.mem_map,← mem_entries]
  constructor
  · rintro ⟨⟨a,b⟩,m,rfl⟩
    obtain ⟨e,h⟩ := List.mem_filter.mp m
    have eq : a = i := Fin.ext (beq_iff_eq.mp h)
    exact eq ▸ e
  · exact fun e => ⟨(i,x),List.mem_filter.mpr ⟨e,by simp⟩,rfl⟩

theorem nodup_transpose (i : Fin q) : (transpose m q i).Nodup := by
  rw [transpose_eq]
  apply List.Nodup.map_on _ ((entries_nodup m q).filter _)
  intro x mx y my e
  exact Prod.ext (Fin.ext ((beq_iff_eq.mp (List.mem_filter.mp mx).2).trans
    (beq_iff_eq.mp (List.mem_filter.mp my).2).symm)) e

theorem transpose_le :
    ((List.finRange q).map (fun x => (transpose m q x).length)).sum ≤
      ∑ x, (m x).keys.length := by
  have h := Buckets.total (fun x => x.1.val) q (entries m q)
  rw [← Fin.sum_univ_eq_sum_range,entries,List.length_flatMap] at h
  have b := columns_le m q
  simp only [List.length_map] at h
  rw [sum_finRange]
  refine le_trans (sum_le_sum ?_) (h.trans b)
  intro i _
  rw [transpose_eq,List.length_map,Buckets.lookup _ _ _ i.isLt]
  rfl

end Columns
end UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
