import UMP.Layered

/-!
# Successful long calls and the final failed search in the same history

Index from the end, as in `Cost.searchBudget`. No alignment assumption
on the number of short successes is needed. The endpoint of the prefix
is the start of the supplied suffix route.
-/

namespace UMP.HI
open Finset

/-- First long layer after the numerical distances 1,3. An exact odd
square belongs to the long part under the strict Cost.short test. -/
def longLayer (r : ℕ) := max 2 (((r-1).sqrt+1)/2)

theorem longLayer_le (r : ℕ) : longLayer r ≤ Layered.cutoff r := by
  have h := Nat.sqrt_le_sqrt (Nat.sub_le r 1)
  unfold longLayer Layered.cutoff
  omega

theorem longLayer_large (r : ℕ) : r ≤ (2*longLayer r+1)*(2*longLayer r+1) := by
  have lt : (r-1).sqrt < 2*longLayer r+1 := by unfold longLayer; omega
  have := Nat.sqrt_lt.mp lt
  omega

theorem longLayer_short {a r : ℕ} (lo : 2 ≤ a) (hi : a < longLayer r) :
    2*a+1 ∈ Cost.short r := by
  have le : 2*a+1 ≤ (r-1).sqrt := by unfold longLayer at hi; omega
  have up := Nat.sqrt_le_self (r-1)
  have := Nat.le_sqrt.mp le
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,by omega⟩

theorem short_openings (r : ℕ) : longLayer r - 2 ≤ (Cost.short r).card := by
  have sub : (Ico 2 (longLayer r)).image (fun a => 2*a+1) ⊆ Cost.short r := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    exact longLayer_short (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
  have b := card_le_card sub
  rw [card_image_of_injective _ (by intro a b e; dsimp only at e; omega),Nat.card_Ico] at b
  exact b

end UMP.HI

namespace UMP.Route
open Finset Layers Layered

variable {F : Type} [Field F] {r n a q calls probes C : ℕ} {A : PairMatrix F r n}
    {b s t : Selection n} {l pre : List (Selection n)}

theorem suffix_deficit (h : Route A s l t) (rd : Ready A a s) :
    l.length * (2*a+2) ≤ r := by
  have small := rd.approx h.optimal.1
  rw [h.length,Nat.mul_add,Nat.add_mul,one_mul] at small
  have cap := h.capacity
  rw [Nat.mul_comm,Nat.add_mul,Nat.mul_assoc]
  omega

theorem long_count (h : Route A s l t) (rd : Ready A a s)
    (large : r ≤ (2*a+1)*(2*a+1)) :
    l.length * (2*a+2) ≤ r ∧ l.length ≤ r.sqrt := by
  have cap := h.suffix_deficit rd
  refine ⟨cap,?_⟩
  by_contra! more
  have le : r.sqrt+1 ≤ 2*a+2 := by
    have sq := Nat.sqrt_le r
    have up := Nat.mul_self_le_mul_self_iff.mp (sq.trans large)
    omega
  exact (Nat.lt_succ_sqrt r).not_ge ((Nat.mul_le_mul more le).trans cap)

theorem suffix_count (h : Route A s l t) (rd : Ready A (cutoff r) s) :
    l.length * (2*cutoff r+2) ≤ r ∧ l.length ≤ r.sqrt :=
  h.long_count rd ((HI.longLayer_large r).trans
    (Nat.mul_self_le_mul_self_iff.mpr (by have := HI.longLayer_le r; omega)))

theorem suffix_distances (h : Route A s l t) (rd : Ready A a s)
    (idx : q ∈ Icc 1 l.length) : 2*a+1 ≤ lengths s l q := by
  induction h with
  | halt => simp at idx
  | @advance v u w p indep sh tail ih =>
    rw [lengths]
    have low := rd.2 _ sh.1
    split
    · exact low
    · next ne =>
      refine ih ⟨sh.1.1,fun _ g => low.trans ((comparison A).mono indep sh g)⟩ ?_
      rw [mem_Icc,List.length_cons] at idx
      rw [mem_Icc]
      omega

omit [Field F] in
theorem lengths_prefix (join : (b :: pre).getLast? = some s) (lim : q ≤ l.length) :
    lengths b (pre ++ l) q = lengths s l q := by
  induction pre generalizing b with
  | nil =>
    have eq : b = s := Option.some.inj join
    rw [eq,List.nil_append]
  | cons x xs ih =>
    rw [List.cons_append,lengths,ite_eq_right]
    · exact ih (b := x) join
    · rw [List.length_append]; omega

theorem long_budget (h : Route A s l t) (rd : Ready A a s) (large : r ≤ (2*a+1)*(2*a+1))
    (join : (b :: pre).getLast? = some s) :
    l.length ≤ (Cost.tail r (lengths b (pre ++ l))).card := by
  have sub : Icc 1 l.length ⊆ Cost.tail r (lengths b (pre ++ l)) := by
    intro q idx
    have le := mem_Icc.mp idx
    have cap := h.capacity
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le.1,by omega⟩,?_⟩
    rw [lengths_prefix join le.2]
    have len := h.suffix_distances rd idx
    exact large.trans (Nat.mul_le_mul len len)
  simpa [Nat.card_Icc] using card_le_card sub

theorem suffix_budget (h : Route A s l t) (rd : Ready A (cutoff r) s)
    (join : (b :: pre).getLast? = some s) :
    l.length ≤ (Cost.tail r (lengths b (pre ++ l))).card :=
  h.long_budget rd ((HI.longLayer_large r).trans
    (Nat.mul_self_le_mul_self_iff.mpr (by have := HI.longLayer_le r; omega))) join

/-- Each short distance may open one search. The long suffix uses one
per success and permits the last negative result even when it is empty. -/
theorem long_search (h : Route A s l t) (rd : Ready A a s) (large : r ≤ (2*a+1)*(2*a+1))
    (join : (b :: pre).getLast? = some s) (hc : calls ≤ (Cost.short r).card + l.length + 1)
    (hp : probes ≤ calls * (C*(2*n)*r)) :
    (probes : ℝ) ≤ C * (↑(2*n) : ℝ) * r * Cost.searchBudget r (lengths b (pre ++ l)) := by
  have sz := h.long_budget rd large join
  have ce : calls ≤ 1 + (Cost.short r).card + (Cost.tail r (lengths b (pre ++ l))).card := by
    omega
  have charge := hp.trans (Nat.mul_le_mul_right _ ce)
  rw [Nat.mul_comm] at charge
  unfold Cost.searchBudget
  exact_mod_cast charge

theorem suffix_search (h : Route A s l t) (rd : Ready A (cutoff r) s)
    (join : (b :: pre).getLast? = some s) (hc : calls ≤ (Cost.short r).card + l.length + 1)
    (hp : probes ≤ calls * (C*(2*n)*r)) :
    (probes : ℝ) ≤ C * (↑(2*n) : ℝ) * r * Cost.searchBudget r (lengths b (pre ++ l)) :=
  h.long_search rd ((HI.longLayer_large r).trans
    (Nat.mul_self_le_mul_self_iff.mpr (by have := HI.longLayer_le r; omega))) join hc hp

/-- Combine the charges for an actual prefix with one opening for each
short layer after distance three and the successive suffix calls. -/
theorem combined_search (h : Route A s l t) (rd : Ready A (HI.longLayer r) s)
    (join : (b :: pre).getLast? = some s) {initial : ℕ}
    (hi : initial ≤ (HI.longLayer r-2) * (C*(2*n)*r))
    (hc : calls ≤ l.length + 1) (hp : probes ≤ calls * (C*(2*n)*r)) :
    ((initial + probes : ℕ) : ℝ) ≤ C * (↑(2*n) : ℝ) * r *
      Cost.searchBudget r (lengths b (pre ++ l)) := by
  apply h.long_search rd (HI.longLayer_large r) join (calls := HI.longLayer r-2 + calls)
  · have := HI.short_openings r
    omega
  · rw [Nat.add_mul]
    exact Nat.add_le_add hi hp

end UMP.Route
