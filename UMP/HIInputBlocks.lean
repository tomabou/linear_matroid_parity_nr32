import UMP.HIConstructBridge

/-!
# Charging reservations to mergers of original blocks

Count only block names seen on original input endpoints. A new name
can replace several old names. Equality of old block names implies
equality of new ones, even when the new representative is auxiliary.
-/

namespace UMP.HI.Config
open Finset
variable {V F : Type} [DecidableEq V] {c : Config V} {s t : State V F}
  {x y : V}

def inputBlocks (c : Config V) (s : State V F) : Finset V :=
  c.input.toFinset.image s.block

structure Credit (c : Config V) (s : State V F) : Prop where
  represented : ∀ z, s.known z = true → s.block z ∈ c.inputBlocks s
  bound : s.used + (c.inputBlocks s).card ≤ c.input.length

theorem Credit.start (c : Config V) (A : V → V → F) : c.Credit (c.start A) := by
  constructor
  · intro z hz
    contradiction
  · change 0 + (c.input.toFinset.image id).card ≤ _
    rw [zero_add]
    exact card_image_le.trans (List.toFinset_card_le _)

theorem original_block (h : x ∈ c.input) : s.block x ∈ c.inputBlocks s :=
  mem_image_of_mem _ (List.mem_toFinset.mpr h)

/-- A strict contraction on the quotient of the input endpoints. -/
theorem contract (preserve : ∀ u v, s.block u = s.block v → t.block u = t.block v)
    (hx : s.block x ∈ c.inputBlocks s) (hy : s.block y ∈ c.inputBlocks s)
    (ne : s.block x ≠ s.block y) (eq : t.block x = t.block y) :
    (c.inputBlocks t).card < (c.inputBlocks s).card := by
  classical
  let next : V → V := fun z => if h : ∃ v, s.block v = z then t.block h.choose else z
  have act (z : V) : next (s.block z) = t.block z := by
    have h : ∃ v, s.block v = s.block z := ⟨z,rfl⟩
    exact (dite_eq_left h).trans (preserve _ _ h.choose_spec)
  have image_eq : c.inputBlocks t = (c.inputBlocks s).image next := by
    unfold inputBlocks
    rw [image_image]
    exact congrArg (fun f => c.input.toFinset.image f) (funext fun z => (act z).symm)
  rw [image_eq]
  apply lt_of_le_of_ne card_image_le
  intro h
  exact ne (card_image_iff.mp h hx hy ((act x).trans (eq.trans (act y).symm)))

theorem Credit.merge (a : c.Credit s)
    (preserve : ∀ u v, s.block u = s.block v → t.block u = t.block v)
    (hx : s.block x ∈ c.inputBlocks s) (hy : s.block y ∈ c.inputBlocks s)
    (ne : s.block x ≠ s.block y) (eq : t.block x = t.block y)
    (added : ∀ z, t.known z = true → s.known z = true ∨ t.block z = t.block x)
    (count : t.used ≤ s.used+1) :
    c.Credit t ∧ (c.inputBlocks t).card < (c.inputBlocks s).card := by
  have drop := contract preserve hx hy ne eq
  have lift (z : V) (hz : s.block z ∈ c.inputBlocks s) : t.block z ∈ c.inputBlocks t := by
    obtain ⟨w,hw,e⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨w,hw,preserve _ _ e⟩
  refine ⟨⟨?_,by have := a.bound; omega⟩,drop⟩
  intro z hz
  rcases added z hz with old|e
  · exact lift _ (a.represented _ old)
  · rw [e]
    exact lift x hx

theorem Credit.limit (a : c.Credit s) : s.used ≤ c.input.length :=
  (Nat.le_add_right _ _).trans a.bound

end UMP.HI.Config
