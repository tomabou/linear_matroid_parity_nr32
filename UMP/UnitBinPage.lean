import UMP.UnitBinLinks
import UMP.UnitPages

/-!
# Simulating the logical distribution with a scalar program

A failed ownership test gives the distinguished invalid destination
`w`. The program then skips the write to the head array. Keys need
only be injective on the address space, with no ordering or hashing.
-/
namespace UMP.UnitCost.Bins
open UnitSearch Positions
variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F]
    {n r : ℕ} (M : PairMatrix F r n) (w : ℕ) (key : V → ℕ)
    (who : V → Option V) (xs : List V)

def encode (w : ℕ) (key : V → ℕ) (who : V → Option V) (xs : List V) : Input :=
  (w,(xs.map fun x => ((who x).map key).getD w).toArray)

def slots (m : ℕ) := (passage M (encode w key who xs) m).1

omit [DecidableEq V] in
theorem sizes (m : ℕ) :
    let z := slots M w key who xs m
    z.2.1.size = w ∧ z.2.2.size = xs.length := by
  induction m with
  | zero => simp [slots,passage,stopping,initial,blank,encode]
  | succ m ih =>
    unfold slots at *
    rw [passage_succ]
    simpa only [link,Array.size_setIfInBounds] using ih

variable {key}
theorem chain_of_prefix (inj : Function.Injective key) (b : V) (fit : key b < w)
    (m : ℕ) (le : m ≤ xs.length) :
    let s := slots M w key who xs m
    Chain xs.toArray s.2.2 m (start s (key b))
      (((xs.take m).reverse).filter fun y => who y == some b) := by
  induction m with
  | zero =>
    simp only [slots,passage,List.range_zero,stopping,initial,start,encode,
      Array.getElem?_ofFn,fit,↓reduceDIte,Option.getD_some,List.size_toArray,List.length_map,
      List.take_zero,List.reverse_nil,List.filter_nil]
    exact .empty
  | succ m ih =>
    have lt : m < xs.length := le
    have seen := ih (Nat.le_of_lt lt)
    let s := slots M w key who xs m
    let data := encode w key who xs
    have a : m < s.2.2.size := lt.trans_eq (sizes M w key who xs m).2.symm
    have v : xs.toArray[m]? = some xs[m] := by simp [lt]
    have h := chain_push (b := data) a v (key b)
      (fit.trans_eq (sizes M w key who xs m).1.symm) seen
    have e : (data.2[m]?.getD 0 = key b) ↔ (who xs[m] == some b) = true := by
      simp only [data,encode,List.getElem?_toArray,List.getElem?_map,List.getElem?_eq_getElem lt,
        Option.map_some,Option.getD_some,beq_iff_eq]
      cases who xs[m] with
      | none => simp [Ne.symm fit.ne]
      | some x => simp [inj.eq_iff]
    unfold slots
    rw [passage_succ,List.take_succ_eq_append_getElem lt]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      List.filter_cons]
    simp only [e] at h
    exact h

theorem page_eq (inj : Function.Injective key) (b : V) (fit : key b < w) :
    let s := (distribute.run M (encode w key who xs.reverse)).1
    let z := read xs.reverse.toArray s.2.2 xs.length (start s (key b))
    z.1 = collectBins who xs b ∧ z.2 ≤ 8 + 12*(collectBins who xs b).length := by
  have h := chain_of_prefix M w who xs.reverse inj b fit xs.length (by simp)
  rw [collectBins_eq, (distribute_spec M _).1]
  have count : (encode w key who xs.reverse).2.size = xs.length := by simp [encode]
  rw [count]
  have t : xs.reverse.take xs.length = xs.reverse := List.take_of_length_le (by simp)
  simp only [t,List.reverse_reverse] at h
  exact h.read_eq (List.length_filter_le _ _)

end UMP.UnitCost.Bins
