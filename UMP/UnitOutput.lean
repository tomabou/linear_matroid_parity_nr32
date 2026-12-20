import UMP.UnitModel
import UMP.CostSets

/-! # Output by point writes into a fresh array

The interface from a selected set supplies one scalar ID per member.
The code is independent of their order. Its value and its cost descend
to the quotient, so the proof needs no canonical sorting step.
-/
namespace UMP.UnitCost
open CostSets

variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}

def outputCode : Code F (Array ℕ) (Array Bool) :=
  .edits .pairs (.bit false) .size
    (.both (.pipe (.both .fst .pairs) .read) (.bit true))

private def writeID (n : ℕ) (xs : Array ℕ) (i : ℕ) (s : Array Bool) : Array Bool × ℕ :=
  (s.setIfInBounds (xs[i]?.getD n) true,10)

private theorem edit_spec (n : ℕ) (xs : Array ℕ) (l : List ℕ) (s : Array Bool) (hs : s.size = n) :
    let z := iterate (writeID n xs) l s
    z.1.size = n ∧ z.2 = 1 + l.length * 12 ∧
      ∀ j : Fin n, z.1[j.val]? = some true ↔
        s[j.val]? = some true ∨ ∃ i ∈ l, xs[i]?.getD n = j.val := by
  induction l generalizing s with
  | nil => simp [iterate,hs]
  | cons i l ih =>
    let t := (writeID n xs i s).1
    have ht : t.size = n := by simp [t,writeID,hs]
    obtain ⟨size,cost,mem⟩ := ih t ht
    refine ⟨size,?_,?_⟩
    · change 10 + 2 + (iterate (writeID n xs) l t).2 = _
      rw [cost,List.length_cons]
      omega
    · intro j
      change (iterate (writeID n xs) l t).1[j.val]? = some true ↔ _
      rw [mem]
      by_cases h : xs[i]?.getD n = j.val
      · simp [t,writeID,h,hs,j.isLt]
      · simp [t,writeID,h,List.mem_cons]

theorem outputCode_spec (A : PairMatrix F r n) (xs : List (Fin n)) :
    let z := outputCode.run A (xs.map Fin.val).toArray
    z.1.size = n ∧ z.2 = 6 + 4*n + 12*xs.length ∧
      ∀ j : Fin n, z.1[j.val]? = some true ↔ j ∈ xs := by
  let arr := (xs.map Fin.val).toArray
  let init := build n (fun _ => (false,1))
  have hi : init.1.size = n := by simp [init,build]
  have hc : init.2 = 2 + n*4 := by simp [init,build]
  have hn : arr.size = xs.length := by simp [arr]
  obtain ⟨size,cost,mem⟩ := edit_spec n arr (List.range arr.size) init.1 hi
  refine ⟨size,?_,?_⟩
  · change 1+init.2+1+1+(iterate (writeID n arr) (List.range arr.size) init.1).2 = _
    rw [cost,hc,List.length_range,hn]
    omega
  · intro j
    change (iterate (writeID n arr) (List.range arr.size) init.1).1[j.val]? = some true ↔ _
    rw [mem]
    have falseBit : init.1[j.val]? = some false := by simp [init,build]
    rw [falseBit]
    simp only [List.mem_range,hn,arr,
      Option.some.injEq,Bool.false_eq_true,false_or]
    constructor
    · rintro ⟨i,h,eq⟩
      have he : xs[i].val = j.val := by simpa [h] using eq
      exact (Fin.ext he) ▸ List.getElem_mem h
    · intro h
      obtain ⟨i,hi,e⟩ := List.getElem_of_mem h
      exact ⟨i,hi,by simp [hi,e]⟩

private theorem outputCode_perm (A : PairMatrix F r n) {xs ys : List (Fin n)} (e : xs.Perm ys) :
    outputCode.run A (xs.map Fin.val).toArray = outputCode.run A (ys.map Fin.val).toArray := by
  obtain ⟨sx,cx,hx⟩ := outputCode_spec A xs
  obtain ⟨sy,cy,hy⟩ := outputCode_spec A ys
  refine Prod.ext ?_ (by rw [cx,cy,e.length_eq])
  apply Array.ext (sx.trans sy.symm)
  intro i hi hj
  have lt : i < n := hi.trans_eq sx
  have h := (hx ⟨i,lt⟩).trans (e.mem_iff.trans (hy ⟨i,lt⟩).symm)
  rw [Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hj] at h
  exact Bool.eq_iff_iff.mpr (by simpa only [Option.some.injEq] using h)

def writeSelection (A : PairMatrix F r n) (s : Selection n) : Array Bool × ℕ :=
  Quot.lift (fun xs : List (Fin n) => outputCode.run A (xs.map Fin.val).toArray)
    (fun _ _ e => outputCode_perm A e) s.val

theorem writeSelection_spec (A : PairMatrix F r n) (s : Selection n) :
    let z := writeSelection A s
    z.1.size = n ∧ z.2 = 6 + 4*n + 12*s.card ∧ selected n z.1 = s := by
  rcases s with ⟨⟨xs⟩,hs⟩
  obtain ⟨sz,c,mem⟩ := outputCode_spec A xs
  refine ⟨sz,c,?_⟩
  ext i
  rw [selected,Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  exact mem i

end UMP.UnitCost
