import UMP.HIShellActive

/-! # Complementary panels on the live part of the finite table -/
namespace UMP.HI.Face.Stair.Layout
open Finset
variable {I W F R C : Type} [Field F] {n r : ℕ} {L start tip : I → ℕ}
    {m : Menu I n}

def strips (a : ℕ) (k : R → ℕ) [Fintype R] (j : Fin (a+1)) :=
  univ.filter fun i => min (k i) (2*a+1-k i) = j.val ∧ k i ≤ 2*a+1

theorem strips_disjoint (a : ℕ) (k : R → ℕ) [Fintype R] :
    (∑ j, (strips a k j).card) ≤ Fintype.card R := by
  classical
  rw [← card_biUnion]
  · exact card_le_univ _
  · intro i _ j _ ne
    exact disjoint_left.mpr fun u hu hv => ne (Fin.ext
      ((mem_filter.mp hu).2.1.symm.trans (mem_filter.mp hv).2.1))

def basic (start : I → ℕ) (a : ℕ) (u : Row L m tip r) :=
  height start (2*a+1) (row u)

def other (start : I → ℕ) (a : ℕ) (u : Col L m tip) :=
  height start (2*a+1) (col (r := 0) u)

theorem matching_strip {a : ℕ} {b c : ℕ} (tot : b + c = 2*a+1) :
    ∃ j : Fin (a+1), min b (2*a+1-b) = j.val ∧ min c (2*a+1-c) = j.val := by
  exact ⟨⟨min b c,by omega⟩,by simp only; omega⟩

theorem strip_grades {a : ℕ} {b c : ℕ} {j : Fin (a+1)}
    (i : min b (2*a+1-b) = j.val ∧ b ≤ 2*a+1)
    (k : min c (2*a+1-c) = j.val ∧ c ≤ 2*a+1)
    (hb : (b+1)%2 = 1) (hc : c%2 = 1) : b+c = 2*a+1 := by
  omega

variable [Fintype I] [DecidableEq I] {g : Fin n → I} {x : I → Selection n → W → F}

/-- Allocate each address at most once, with panel number equal to the
smaller complementary grade. These dimensions even allow inactive
positions as padding. No nonemptiness assumption is needed. -/
theorem panel_area {A : PairMatrix F r n} {s : Selection n} (ind : Independent A s)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (a : ℕ) (start : I → ℕ) :
    let b := basic (L := L) (m := m) (tip := tip) (r := r) start a
    let c := other (L := L) (m := m) (tip := tip) start a
    (∑ j, (strips a b j).card * (strips a c j).card) ≤ 30*(2*n)*r ∧
    (∑ j, ((strips a b j).card + (strips a c j).card)) ≤ 6*r + 5*(2*n) := by
  intro b c
  obtain ⟨_,rb,rc,prod⟩ := area ind P Q
  have hb := strips_disjoint a b
  have hc := strips_disjoint a c
  constructor
  · rw [Fintype.card_prod] at prod
    refine le_trans ?_ ((Nat.mul_le_mul_right _ hb).trans prod)
    rw [sum_mul]
    exact sum_le_sum fun j _ => Nat.mul_le_mul_left _ (card_le_univ _)
  · rw [sum_add_distrib]
    exact add_le_add (hb.trans rb) (hc.trans rc)

end UMP.HI.Face.Stair.Layout
