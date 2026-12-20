import UMP.HIRoundPairs

/-!
# Charging dynamic slots to basis and nonbasis names

Arrange the original input with the basis first. Entries on even
levels belong to the basis side. On odd levels every Grow contact
must therefore be found in the basis prefix. The initial bases and
inserted names (including retired entries) can each be charged once
to a bounded number of copies of the corresponding original side.
-/

namespace UMP.HI.Model.Span

open Finset Meter

variable {S V : Type} {m : Model S V} {b : Span m} {r : ℕ}

/-- The side predicate can be supplied by HI.Bipartite.flip and
the level invariant on the scheduler's state type. -/
structure Layout (m : Model S V) (r : ℕ) where
  base : V → Bool
  ordered : ∀ j v, m.input j = some v → base v = true → j < r
  side : ∀ s k i u, m.vl s k i = some u → (base u = true ↔ k%2 = 0)
  cross : ∀ s u v, m.edge s u v = true → base u ≠ base v

def Layout.prefixPlan (l : Layout m r) : Prefix m where
  size k := if k%2 = 0 then m.inputs else r
  valid := by
    intro s k i j h hj
    split
    · exact hj
    · next odd =>
        obtain ⟨u,v,hu,hv,_,he⟩ := h
        apply l.ordered j v hv
        have h₁ := mt (l.side s k i u hu).mp odd
        have h₂ := l.cross s u v he
        cases e : l.base u <;> cases f : l.base v <;> simp_all

/-- All slot indices, including holes previously retired. -/
def places (k e : ℕ) (x : Sizes) : Finset (Σ _ : ℕ, ℕ) :=
  (parity k e).sigma fun i => range (x i)

/-- A slot allocation can use up to a copies of n names. -/
structure Charge (k e : ℕ) (x : Sizes) (a n : ℕ) where
  name : (Σ _ : ℕ, ℕ) → ℕ × ℕ
  fits : ∀ z ∈ places k e x, (name z).1 < a ∧ (name z).2 < n
  fresh : Set.InjOn name ↑(places k e x)

theorem Charge.total_le {k e a n : ℕ} {x : Sizes} (h : Charge k e x a n) :
    total k e x ≤ a*n := by
  have sub : (places k e x).image h.name ⊆ range a ×ˢ range n := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    simpa only [mem_product, mem_range] using h.fits y hy
  have bound := card_le_card sub
  rw [card_image_of_injOn h.fresh] at bound
  simpa [places, total] using bound

theorem AppendOnly.rectangular (mono : b.AppendOnly) (l : Layout m r) (k : ℕ) (s : S)
    {a d : ℕ} (even : Charge k 0 (b.limit (m.freeze k s).state) a r)
    (odd : Charge k 1 (b.limit (m.freeze k s).state) d m.inputs) :
    (b.countFreeze l.prefixPlan k s).2 ≤ (a+d+a*d)*m.inputs*r := by
  apply mono.tests _ _ _ _ _ even.total_le odd.total_le
  · intro j hj
    simp [Layout.prefixPlan, hj]
  · intro j hj
    simp [Layout.prefixPlan, hj]

end UMP.HI.Model.Span
