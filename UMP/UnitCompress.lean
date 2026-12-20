import UMP.DedupCore

/-!
# Finite alphabet reduction for the charged solver

The only extra literal data are a vector listing the ground field, with
erased proofs of bijectivity. Refinement by that fixed alphabet is
implemented by scalar tests. No bit packing of the columns is used.
-/
namespace UMP.UnitAlphabet
open Dedup

structure Letters (F : Type) (q : ℕ) where
  vals : Vector F q
  complete : Function.Bijective (fun i : Fin q => vals[i.val])

variable {F : Type} {n r q : ℕ}

noncomputable def Letters.fixed [Fintype F] : Letters F (Fintype.card F) :=
  ⟨Vector.ofFn (Fintype.equivFin F).symm, by
    simp⟩

/-- This number is used solely in the proof of the sorting and class
movement estimates, never allocated or computed by the machine. -/
def depth (q r : ℕ) := (6+2*q)*r

theorem reduced_limit [Field F] [Fintype F] (L : Letters F q)
    {A : PairMatrix F r n} (ad : Admissible A) {m : ℕ} (c : Compression A m) :
    32 * m ≤ 2^(depth q r) := by
  have h : m ≤ q^(2*r) := by
    let e : Fin q ≃ F := Equiv.ofBijective _ L.complete
    simpa only [← Fintype.card_congr e,Fintype.card_fin] using c.alphabet_bound
  have le : 5 + q * (2*r) ≤ depth q r := by
    unfold depth
    nlinarith [ad.1]
  calc
    _ ≤ 2^5 * (2^q)^(2*r) := Nat.mul_le_mul (by decide)
      (h.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    _ = 2^(5+q*(2*r)) := by rw [pow_add,pow_mul 2 q]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) le

end UMP.UnitAlphabet
