import UMP.HIRound

/-!
# Local requirements on discoveries, pivots and mergers

A newly labeled upper end is at the complement of its predecessor in
the current level sum. The predecessor is no higher than the low bucket
being examined. If the high bucket is the current one, insertion is at
a strictly later slot. These properties are local to a single update.
-/

namespace UMP.HI.Model

variable {S V : Type} (m : Model S V)

structure Discovery (s t : S) (k i j : ℕ) : Prop where
  removed : ¬m.Free t k i j
  free : ∀ p a b, m.Free t p a b → m.Free s p a b ∨ k+1 ≤ p
  edge : ∀ p a q b, m.Edge t p a q b → m.Edge s p a q b ∨ (k+1 ≤ p ∧ k ≤ q)

structure Merger (s t : S) (k h i j : ℕ) : Prop where
  removed : ¬m.Edge t h i (2*k+1-h) j
  free : ∀ p a b, m.Free t p a b → m.Free s p a b ∨ k+1 ≤ p
  edge : ∀ p a q b, m.Edge t p a q b → m.Edge s p a q b ∨
    (∃ c : ℕ, p+c = 2*k+1 ∧ c ≤ q ∧ c ≤ 2*k+1-h ∧ (p = h → i < a)) ∨ k+1 ≤ q

/-- The callbacks have obligations only when the exact executable guard
succeeds. P stores any additional structural invariants needed by them. -/
structure Law (P : S → Prop) : Prop where
  grow : ∀ {s k i j u v}, m.Growing P k i j s → i < m.width → j < m.inputs →
    m.vl s k i = some u → m.input j = some v → m.unseen s v = true → m.edge s u v = true →
    let t := m.discover s k u v (m.edge s u (m.mate v))
    P t ∧ m.Fits t ∧ m.Discovery s t k i j
  shrink : ∀ {s k h i j u v}, m.Inspecting P k h i j s → k < h → h ≤ 2*k+1 →
    i < m.width → j < m.width → m.vl s h i = some u → m.vl s (2*k+1-h) j = some v →
    m.edge s u v = true → m.separate s u v = true → m.sameRoot s u v = true →
    let t := m.merge s k u v
    P t ∧ m.Fits t ∧ m.Merger s t k h i j

end UMP.HI.Model
