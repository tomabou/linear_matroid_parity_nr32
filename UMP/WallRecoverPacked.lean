import UMP.WallRecoverCharge

/-! # One scan with compact grade buckets and counted search attempts

First-match queries are instrumented in the actual passes. The count
also includes each ordered pair inspected in the middle and every entry
considered at the final join, including candidates that are discarded.
Index allocation, the list of input positions and the number of entries
inspected during validation are bounded separately. -/
namespace UMP.Shell.Chain.Probe.Packed

variable {k h p f : ℕ} {E F : Type} [Field F] [DecidableEq F] [AddCommGroup E] [Module F E]
    {M : Matrix (Position k) (Position k) F} {a : Position k → ℕ}
    {v : Position k → E}

def walk (M : Matrix (Position k) (Position k) F) (a : Position k → ℕ)
    (h p f : ℕ) (v : Position k → E) : List E × ℕ :=
  let q := fill a h p f
  if ready a q h p f then
    let ids := read q h p f
    if f ≤ h then
      let front := ahead M a ids p (f-p)
      let left := front.1.map Prod.fst
      ((left.filter fun u => decide (a u = f)).map v, front.2 + left.length)
    else
      let b := 2*h+1-f
      let front := ahead M a ids p (b-p)
      let rear := behind M a ids h (h-b)
      let join := front.1.map Prod.fst ×ˢ rear.1.map Prod.fst
      let directions := (join.filter fun w => decide
        (a w.1 = b ∧ w.1 ≠ test _ ∧ a w.2.1 = f ∧ a w.2.2 = f)).map fun w =>
          direction M v w.1 w.2.1 w.2.2
      (directions,front.2 + rear.2 + join.length)
  else ([],0)

theorem walk_spec (L : Layout a swap (anchor _) (test _) h p f)
    (num : f = p+k) (tight : Complementary (2*h+1) a M) :
    (walk M a h p f v).1 = scan M a h p f v ∧
    (walk M a h p f v).2 ≤ 16*k+12 := by
  by_cases ok : ready a (fill a h p f) h p f = true
  · obtain ⟨same,width⟩ := ready_spec ok
    have cap := L.cap
    by_cases low : f ≤ h
    · obtain ⟨left,short,cost⟩ := ahead_spec (p := p) M a _ width (f-p)
      simp only [walk,ok,↓reduceIte,same,low,scan,List.length_map]
      exact ⟨by rw [left],by omega⟩
    · let b := 2*h+1-f
      obtain ⟨left,short,cost⟩ := ahead_spec (p := p) M a _ width (b-p)
      obtain ⟨right,few,fee⟩ := behind_spec (h := h) M a _ width (h-b)
      simp only [walk,ok,↓reduceIte,same,low,scan,List.length_product,List.length_map]
      refine ⟨by rw [left,right],?_⟩
      have size := Nat.mul_le_mul short few
      dsimp only [b] at *
      omega
  · have none : scan M a h p f v = [] := by
      by_contra ne
      obtain ⟨z,mem⟩ := List.exists_mem_of_ne_nil _ ne
      have pf : p ≤ f := by omega
      have size : Fintype.card (Position k) = 2*(f-p+1) := by
        simp only [Position,V,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
        omega
      exact ok (ready_of_shape (((scan_iff tight pf L.cap z).mp mem).profile L pf size tight))
    simp [walk,ok,none]

end UMP.Shell.Chain.Probe.Packed
