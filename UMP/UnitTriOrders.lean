import UMP.CostCursorSweep
import UMP.CostSets
import UMP.ThreePanelDense

/-! # Ordered stage-three inputs from two array scans

`s` and `Z` arrive as occurrence lists with no repetitions. Scatter their
IDs and read their masks in increasing order. Both lists of pair IDs are
obtained in a single pass over the same mask. The sorted lists appear in
the specification only. Costs include final guards and all endpoint writes.
-/

namespace UMP.Dictionary.Three.Batch.Indexed
open Finset CostSets Root.UnitStep.Stack

variable {n r : ℕ} {s : Selection n}

structure Orders (s : Selection n) (Z : Finset (Fin r)) where
  single : List ↥Z
  fresh : List (New s)
  old : List (Old s)
  requests : List (Old s × Old s)

/-- Each index takes a loop guard, advance, bit read, branch, write and
output cursor advance. The carried index proofs have no data at runtime. -/
private def classify (s : Selection n) (a : Vector Bool n)
    (ha : ∀ i : Fin n, a[i.val] = true ↔ i ∈ s) :
    List (Fin n) → (List ↥s × List (New s)) × ℕ
  | [] => (([],[]),1)
  | i::xs =>
    let z := classify s a ha xs
    if h : a[i.val] = true then
      ((⟨i,(ha i).mp h⟩ :: z.1.1, z.1.2), z.2+6)
    else
      let y : New s := ⟨i,mem_sdiff.mpr ⟨mem_univ _, mt (ha i).mpr h⟩⟩
      ((z.1.1, y::z.1.2), z.2+6)

/-- For each selected pair, read the ID, form the two scalar keys,
emit two old endpoints and the two positions of the request. Include
loop control, constant construction and cursor advances. -/
private def expand : List ↥s → (List (Old s) × List (Old s × Old s)) × ℕ
  | [] => (([],[]),1)
  | i::is =>
    let z := expand is
    let x := (i,false)
    let y := (i,true)
    ((x::y::z.1.1,(x,y)::z.1.2),z.2+16)

def orders (s : Selection n) (Z : Finset (Fin r)) : Orders s Z × ℕ :=
  let singles := diff Z ∅
  let mask := scatterSet s
  let ids := classify s mask.1 (scatterSet_bit s) (List.finRange n)
  let endpoints := expand ids.1.1
  (⟨singles.1, ids.1.2, endpoints.1.1, endpoints.1.2⟩,
    singles.2.length + mask.2.length + ids.2 + endpoints.2 + 7)

def key (s : Selection n) (i : Old s) : Fin (2*n) :=
  ⟨2*i.1.val.val + i.2.toNat, by
    have := i.1.val.isLt
    cases h : i.2 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega⟩

theorem key_inj (s : Selection n) : Function.Injective (key s) := by
  rintro ⟨x,b⟩ ⟨y,c⟩ e
  have a := congrArg Fin.val e
  cases b <;> cases c <;> simp [key] at a ⊢ <;> first | omega | exact Subtype.ext (Fin.ext (by omega))

private theorem classify_spec (s : Selection n) (a : Vector Bool n)
    (ha : ∀ i : Fin n, a[i.val] = true ↔ i ∈ s) (xs : List (Fin n)) :
    (classify s a ha xs).1.1 = xs.filterMap (CostSets.select s) ∧
    (classify s a ha xs).1.2 = xs.filterMap (CostSets.select (univ \ s)) ∧
    (classify s a ha xs).2 = 1 + 6 * xs.length := by
  induction xs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i xs ih =>
    by_cases h : i ∈ s
    · have h' := (ha i).mpr h
      simp [classify, h', CostSets.select, h, ih.1, ih.2.1, ih.2.2, Nat.mul_succ, Nat.add_assoc]
    · have h' := mt (ha i).mp h
      simp [classify, h', CostSets.select, h, ih.1, ih.2.1, ih.2.2, Nat.mul_succ, Nat.add_assoc]

private theorem expand_spec (xs : List ↥s) :
    let qs := xs.map fun i => ((i,false),(i,true))
    (expand xs).1.1 = qs.flatMap (fun p => [p.1,p.2]) ∧
    (expand xs).1.2 = qs ∧ (expand xs).2 = 1 + 16 * xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i xs ih =>
    dsimp only at ih ⊢
    simp [expand, ih.1, ih.2.1, ih.2.2, Nat.mul_succ, Nat.add_assoc]

theorem orders_spec (s : Selection n) (Z : Finset (Fin r)) :
    (orders s Z).1 = ⟨roots Z,unused s,Dense.pairs s,centers s⟩ ∧
    (orders s Z).2 ≤ 200*(n+r+1) := by
  obtain ⟨hz,_,hzc⟩ := diff_spec Z ∅
  simp at hz
  have hm := scatterSet_le s
  have hs : s.card ≤ n := by simpa using card_le_univ s
  have hc := classify_spec s _ (scatterSet_bit s) (List.finRange n)
  rw [select_sorted, select_sorted, List.length_finRange] at hc
  have he := expand_spec (s.attach.sort (· ≤ ·))
  dsimp only at he
  simp only [length_sort,card_attach] at he
  simp only [orders, hz, hc.1,hc.2.1,hc.2.2, he.1, he.2.1, he.2.2]
  exact ⟨rfl, by omega⟩

theorem centers_private (s : Selection n) : ScanCost.Private (centers s) := by
  unfold centers ScanCost.Private
  apply List.Pairwise.map
  intro i j hne
  exact ⟨by simp, by simpa using hne⟩
  exact s.attach.sort_nodup _

theorem pairs_spec (s : Selection n) : (Dense.pairs s).Nodup ∧
    (∀ x, x ∈ Dense.pairs s) ∧ (Dense.pairs s).length = 2*s.card := by
  have aux (xs : List ↥s) (h : xs.Nodup) :
      let ys := (xs.map fun i => ((i,false),(i,true))).flatMap (fun p => [p.1,p.2])
      ys.Nodup ∧ ys.length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.nodup_cons] at h
      obtain ⟨hd,hl⟩ := ih h.2
      simp [hd,hl,List.mem_flatMap,h.1,Nat.mul_succ]
      intro _ _ hx e
      exact h.1 (e ▸ hx)
  obtain ⟨hd,hl⟩ := aux _ (s.attach.sort_nodup (· ≤ ·))
  refine ⟨hd, ?_, ?_⟩
  · rintro ⟨i,b⟩
    cases b <;> simp [Dense.pairs, centers, List.mem_flatMap]
  · rw [length_sort,card_attach] at hl
    exact hl

end UMP.Dictionary.Three.Batch.Indexed
