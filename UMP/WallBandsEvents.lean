import UMP.WallBandsSweep

/-! # Counting the actual repeated thinning and transfer

At each level the planner receives the filtered columns of the same
panel that supplies the transfer's rows. Both input counts fit in one
copy each of the physical matrix across the whole sweep. Repeated port
names are still counted with physical multiplicity here.
-/
namespace UMP.Shell.Chain.Probe.Sweep
open Finset TreeBasis TreeTransfer TreeTransfer.Twins

variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {M : Matrix (Position m) (Position m) F} {a : Position m → ℕ} {h p f : ℕ}

theorem sum_positions (g : Position m → ℕ) :
    ((positions m).map g).sum = ∑ i, g i := by
  have e : (positions m).toFinset = univ := by ext; simp [allPositions]
  rw [← List.sum_toFinset _ (distinct m),e]

theorem filter_sum (g : Position m → F) :
    ((positions m).filter (fun x => decide (g x ≠ 0))).length =
      ∑ x, if g x ≠ 0 then 1 else 0 := by
  rw [← sum_positions]
  generalize positions m = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases z : g x = 0 <;> simpa [z,Nat.add_comm] using ih

def mass (B : Position m → Position m → F) :=
  ∑ y, ∑ x, if B y x ≠ 0 then 1 else 0

theorem row_mass :
    nnz (positions m) (rows M a h f) = mass (panel M a h f) := by
  rw [nnz,sum_positions]
  exact sum_congr rfl (fun i _ => filter_sum _)

theorem col_mass :
    nnz (positions m) (columns M a h p f) ≤ mass (panel M a h f) := by
  rw [nnz,sum_positions,mass,sum_comm]
  apply sum_le_sum
  intro x _
  unfold columns
  exact (List.length_filterMap_le _ _).trans (filter_sum (fun y => panel M a h f y x)).le

theorem panels_mass (M : Matrix (Position m) (Position m) F) (a : Position m → ℕ) (h l : ℕ) :
    (∑ i ∈ range l, mass (panel M a h (h+1+i))) ≤ mass M := by
  let e : Position m ≃ Position m :=
    ⟨swap,swap,by rintro (i|i|i) <;> rfl,by rintro (i|i|i) <;> rfl⟩
  simp only [mass]
  rw [sum_comm]
  conv_rhs => rw [← Equiv.sum_comp e]
  apply sum_le_sum
  intro y _
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  change _ ≤ if M (swap y) x ≠ 0 then 1 else 0
  have pass (i : ℕ) :
      (if panel M a h (h+1+i) y x ≠ 0 then 1 else 0) ≤
      if i = a y - (h + 2) then (if M (swap y) x ≠ 0 then 1 else 0) else 0 := by
    unfold panel
    split
    · next cond =>
      rw [ite_eq_left (show i = a y - (h+2) by omega)]
    · simp
  refine (sum_le_sum (fun i _ => pass i)).trans ?_
  rw [sum_ite_eq']
  split <;> omega

section
variable (M a h p)
/-- Pops, tested candidates and retained edge records of one transition. -/
def events (i : ℕ) :=
  let o := advance M a h p (h+1+i) (pass M a h p i)
  o.1 + o.2.1 + o.2.2.length
end

theorem step_cost (L : Layout a swap (anchor _) (test _) h p f)
    (tight : Complementary (2*h+1) a M) (i : ℕ) (cap : h+1+(i+1) ≤ f) :
    events M a h p i + 2 * (pass M a h p (i+1)).length ≤
      2 * (pass M a h p i).length +
        (15 * (positions m).length + 44 * mass (panel M a h (h+1+i))) := by
  obtain ⟨_,pops,trials,size,_⟩ := advance_spec (f := h+1+i) L tight (by omega) cap _
    (pass_spec L tight i (by omega))
  rw [row_mass] at trials
  have := col_mass (p := p) (f := h+1+i) (M := M) (a := a) (h := h)
  simp only [events,pass,TreeTransfer.Twins.pairs,List.length_map]
  omega

theorem events_le (L : Layout a swap (anchor _) (test _) h p f)
    (tight : Complementary (2*h+1) a M) (l : ℕ) (cap : h+1+l ≤ f) :
    (∑ i ∈ range l, events M a h p i) + 2*(pass M a h p l).length ≤
      (2+15*l)*(2*m+2) + 44 * mass M := by
  have init : (pass M a h p 0).length ≤ (positions m).length := by
    rw [pass,center,List.length_map]
    exact List.length_filter_le _ _
  have prefixBound (d : ℕ) (upto : d ≤ l) :
      (∑ i ∈ range d, events M a h p i) + 2*(pass M a h p d).length ≤
        2*(positions m).length +
          ∑ i ∈ range d, (15 * (positions m).length + 44 * mass (panel M a h (h+1+i))) := by
    induction d with
    | zero => simp; omega
    | succ i ih =>
      have paid := step_cost L tight i (by omega)
      have prior := ih (by omega)
      rw [sum_range_succ,sum_range_succ]
      omega
  have bound := prefixBound l le_rfl
  have len : (positions m).length = 2*m+2 := by simp [positions]; omega
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum,len] at bound
  refine bound.trans ?_
  rw [← Nat.add_assoc,show 2*(2*m+2) + l*(15*(2*m+2)) = (2+15*l)*(2*m+2) by ring]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (panels_mass M a h l)) _

end UMP.Shell.Chain.Probe.Sweep
