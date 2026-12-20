import UMP.WideExample
import UMP.LayerCost

/-!
# Exponential behavior of the current layer enumeration

The order of the early choices is irrelevant. The example already has
distinct pairs and full row rank. The resulting selection is optimal when
the long-distance phase starts, but the first-call scans still visit a
layer with exponentially many rejected candidates.
-/

namespace UMP.WideExample
open Layers Layered

variable {F : Type} [Field F] [DecidableEq F] {r n k : ℕ}

def measuredLate (A : PairMatrix F r n) :=
  counted A (r/2-cutoff r) (cutoff r) (early A).2

theorem measuredLate_eq (A : PairMatrix F r n) : (measuredLate A).1 = late A :=
  counted_eq _ _ _ _

theorem exponential (F : Type) [Field F] [DecidableEq F] (k : ℕ) (hk : 2 ≤ k) :
    let A := input F k (by omega)
    Admissible A ∧ Function.Injective (Dedup.word A) ∧
    Optimal A (early A).2 ∧ (early A).2.card = k ∧
    (late A).1 = [] ∧ (measuredLate A).1 = late A ∧
    2^(k-1) ≤ (measuredLate A).2 := by
  intro A
  have h := (early_spec A).1
  have hb (i) (hi : i ∉ (early A).2) (ht : Independent A (insert i (early A).2)) : False := by
    obtain ⟨g,len⟩ := UnitPhase.accepted hi ht
    have := h.2 _ g.1
    unfold cutoff at this
    omega
  obtain ⟨ho,hc⟩ := blocked h.1 hb
  refine ⟨admissible _ _ _, distinct _ _ _, ho,hc,?_, measuredLate_eq A, expensive ho hc hk⟩
  have hl := late_route A
  have hs := ho.2 _ hl.optimal.1
  rw [hl.length] at hs
  exact List.eq_nil_of_length_eq_zero (by omega)

end UMP.WideExample
