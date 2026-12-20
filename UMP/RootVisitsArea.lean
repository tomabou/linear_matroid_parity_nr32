import UMP.RootVisitsMeter
import UMP.RootLayout

/-! # A strip injection for each of the two physical panel orientations -/

namespace UMP.HI.Face.Stair.Layout
open Finset Sum Root.UnitStep.Stack
variable {I W F X Y : Type} [Field F] {n r a : ℕ} {L start tip : I → ℕ}
    {m : Menu I n}

private theorem row_bit (u : Row L m tip r) : bit tip (row u) = 1 := by
  rcases u with p|(p|v)
  · exact ite_eq_left p.property
  · exact ite_eq_left p.property
  · rfl

private theorem col_bit (bits : ∀ i, tip i ≤ 1) (u : Col L m tip) :
    bit tip (col (r := r) u) = 0 := by
  rcases u with p|p
  all_goals
    have := bits p.val.1
    have e := p.property
    change offset p.val % 2 = 1 - tip p.val.1 at e
    change (if offset p.val % 2 = tip p.val.1 then 1 else 0) = 0
    split <;> omega

private theorem inject_card [Fintype X] {s : Finset Y} {V : Type}
    (f : X → V) (inj : Function.Injective f) (g : Y → V)
    (h : ∀ x, ∃ y ∈ s, g y = f x) : Fintype.card X ≤ s.card := by
  choose z m eq using h
  let u : X → ↥s := fun x => ⟨z x,m x⟩
  have h' : Function.Injective u := by
    intro i j ij
    apply inj
    rw [← eq,← eq,show z i = z j from congrArg Subtype.val ij]
  simpa using Fintype.card_le_of_injective u h'

variable [Fintype I] [Fintype X]

private theorem on_basic {k : ℕ} {j : Fin (a+1)}
    (bits : ∀ i, tip i ≤ 1) (f : X → Cell L m r) (inj : Function.Injective f)
    (ht : ∀ u, height start (2*a+1) (f u) = k)
    (act : ∀ u, (k + bit tip (f u))%2 = 1)
    (level : min k (2*a+1-k) = j.val ∧ k ≤ 2*a+1) (even : k%2 = 0) :
    Fintype.card X ≤ (strips a (basic (L := L) (m := m) (tip := tip) (r := r) start a) j).card := by
  refine inject_card f inj row ?_
  intro u
  have e := classify_roundtrip bits (f u)
  cases h : classify bits (f u) <;> rw [h] at e
  case inl v =>
    change row v = f u at e
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,by unfold basic; rw [e,ht]; exact level⟩,e⟩
  case inr v =>
    change col v = f u at e
    have live := act u
    rw [← e,col_bit bits] at live
    omega

private theorem on_other {k : ℕ} {j : Fin (a+1)}
    (bits : ∀ i, tip i ≤ 1) (f : X → Cell L m r) (inj : Function.Injective f)
    (ht : ∀ u, height start (2*a+1) (f u) = k)
    (act : ∀ u, (k + bit tip (f u))%2 = 1)
    (level : min k (2*a+1-k) = j.val ∧ k ≤ 2*a+1) (odd : k%2 = 1) :
    Fintype.card X ≤ (strips a (other (L := L) (m := m) (tip := tip) start a) j).card := by
  refine inject_card f inj col ?_
  intro u
  have e := classify_roundtrip bits (f u)
  cases h : classify bits (f u) <;> rw [h] at e
  case inl v =>
    change row v = f u at e
    have live := act u
    rw [← e,row_bit] at live
    omega
  case inr v =>
    change col v = f u at e
    have age : other start a v = height start (2*a+1) (col (r := r) v) := by
      rcases v with v|v <;> rfl
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,by rw [age,e,ht]; exact level⟩,e⟩

variable {Z : Finset (Fin r)}

theorem band_strip (cap : ∀ i, start i + L i ≤ 2*a+1) (bits : ∀ i, tip i ≤ 1)
    (Z : Finset (Fin r)) (j : Fin (a+1)) :
    let b := (strips a (basic (L := L) (m := m) (tip := tip) (r := r) start a) j).card
    let c := (strips a (other (L := L) (m := m) (tip := tip) start a) j).card
    let R := Band L m start tip a Z
    Fintype.card (R j.val) * Fintype.card (R (j.val+1)) ≤ b*c ∧
      Fintype.card (R (j.val+1)) ≤ b+c := by
  intro b c R
  have le : j.val ≤ a := by omega
  have z : min j.val (2*a+1-j.val) = j.val ∧ j.val ≤ 2*a+1 := by omega
  have w : min (2*a+1-j.val) (2*a+1-(2*a+1-j.val)) = j.val ∧ 2*a+1-j.val ≤ 2*a+1 :=
    by omega
  by_cases even : j.val%2 = 0
  · have l : Fintype.card (R j.val) ≤ b :=
      on_basic bits _ (low_injective j.val le) (low_grade cap _ le) (low_parity cap _ le) z even
    have h : Fintype.card (R (j.val+1)) ≤ c :=
      on_other bits _ (high_injective j.val) (high_grade cap _ le) (high_parity cap _ le) w (by omega)
    exact ⟨Nat.mul_le_mul l h,by omega⟩
  · have l : Fintype.card (R j.val) ≤ c :=
      on_other bits _ (low_injective j.val le) (low_grade cap _ le) (low_parity cap _ le) z (by omega)
    have h : Fintype.card (R (j.val+1)) ≤ b :=
      on_basic bits _ (high_injective j.val) (high_grade cap _ le) (high_parity cap _ le) w (by omega)
    exact ⟨(Nat.mul_le_mul l h).trans_eq (Nat.mul_comm c b),by omega⟩

variable [DecidableEq I] {g : Fin n → I} {x : I → Selection n → W → F}
    {A : PairMatrix F r n} {s : Selection n}

/-- No uniqueness assumption on the witnesses is needed for the price.
Repeated records, if present, still have separate physical addresses. -/
theorem band_bill (cap : ∀ i, start i + L i ≤ 2*a+1) (ind : Independent A s)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (Z : Finset (Fin r)) :
    Tower.bill (Band L m start tip a Z) (a+1) ≤ 300*(2*n)*r + 14*r + 10*(2*n) := by
  have bits : ∀ i, tip i ≤ 1 := fun i => (P i).bt
  let R := Band L m start tip a Z
  let b := basic (L := L) (m := m) (tip := tip) (r := r) start a
  let c := other (L := L) (m := m) (tip := tip) start a
  obtain ⟨area,width⟩ := panel_area ind P Q a start
  have size : Fintype.card (R 0) ≤ r := by
    have := card_le_univ Z
    simpa [R,Band] using this
  have pay : (∑ j : Fin (a+1), 2 * Fintype.card (R (j.val+1)) *
      (5 * Fintype.card (R j.val) + 1)) ≤
      10 * (∑ j, (strips a b j).card * (strips a c j).card) +
      2 * (∑ j, ((strips a b j).card + (strips a c j).card)) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    obtain ⟨ar,wd⟩ := band_strip (m := m) cap bits Z j
    calc
      _ = 10 * (Fintype.card (R j.val) * Fintype.card (R (j.val+1))) +
          2 * Fintype.card (R (j.val+1)) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ ar) (Nat.mul_le_mul_left _ wd)
  have result := Nat.add_le_add (Nat.mul_le_mul_left 2 size)
    (pay.trans (Nat.add_le_add (Nat.mul_le_mul_left 10 area) (Nat.mul_le_mul_left 2 width)))
  exact result.trans_eq (by ring)

theorem admissible_bill (cap : ∀ i, start i + L i ≤ 2*a+1) (ha : Admissible A)
    (ind : Independent A s)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (Z : Finset (Fin r)) :
    Tower.bill (Band L m start tip a Z) (a+1) ≤ 324*(2*n)*r := by
  have hn : r ≤ 2*n := by
    have h := Matrix.rank_le_card_width A
    rw [ha.2] at h
    simpa [Nat.mul_comm] using h
  have hr : 1 ≤ r := ha.1
  refine (band_bill cap ind P Q Z).trans ?_
  have h₁ : r ≤ 2*n*r := Nat.le_mul_of_pos_left _ (hr.trans hn)
  have h₂ : 2*n ≤ 2*n*r := Nat.le_mul_of_pos_right _ hr
  rw [Nat.mul_assoc 300,Nat.mul_assoc 324]
  omega

end UMP.HI.Face.Stair.Layout
