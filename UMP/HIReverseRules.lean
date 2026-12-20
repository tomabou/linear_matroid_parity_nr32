import UMP.HIReverseRun
import UMP.HIConstructLower

/-!
# Numerical validity from the search invariant

On discovery there are no extra obligations. For an ordinary insertion
only the first arc out of the common ancestor and its separation by
the new mask are needed. Freshness relative to the initial dictionary
is a fixed property of the name supply.
-/

namespace UMP.HI.Reverse
open Model

variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {c : Config V} {P : State V F → Prop} {O : Set V}

theorem rules_of_core
    (core : ∀ s, P s → c.Core s) (space : ∀ s, P s → c.Space s)
    (free : ∀ i b, c.reserve i b ∉ O)
    (arms : ∀ ⦃s k l i j x y⦄, c.model.Inspecting P k l i j s →
      k < l → l ≤ 2*k+1 → i < (c.model (F := F)).width → j < (c.model (F := F)).width →
      c.model.vl s l i = some x → c.model.vl s (2*k+1-l) j = some y →
      c.model.edge s x y = true → c.model.separate s x y = true →
      c.model.sameRoot s x y = true →
      ∀ f, s.fork x y = some f → f.left = f.right → ∀ g, f.high.head? = some g →
        s.labeled f.left = true ∧ Adj s.A f.left g ∧ f.inside s f.left = false) :
    Rules c P O := by
  have old : ∀ (s : State V F) u y mask, ∀ z ∈ O, (c.make s u y mask).old z := by
    intro s u y mask z hz
    have ne : ∀ b, z ≠ c.reserve s.used b := by
      rintro b rfl
      exact free _ _ hz
    exact ⟨ne _,ne _⟩
  constructor
  · intro s k i j x y guard _ _ hx hy un arc
    have a := core s guard.good
    have sp := space s guard.good
    have p := (a.virgin hy un).1
    have root := (a.ord.slots _ _ _ hx).1
    obtain ⟨ha,hb⟩ := p.away (.inl root)
    refine ⟨a.pair_whole p,fun _ => ⟨?_,old _ _ _ _⟩⟩
    exact a.valid sp root (edge_iff.mp arc) (by simp [Config.pair,ha,hb])
      (by simp [Config.pair])
  · intro s k l i j x y st hk hl hi hj hx hy arc sep same f hf eq g hg
    obtain ⟨lab,hit,out⟩ := arms st hk hl hi hj hx hy arc sep same f hf eq g hg
    have mem := List.mem_of_mem_head? (show g ∈ f.high.head? from hg)
    exact ⟨(core s st.good).valid (space s st.good) lab hit out
      (f.contains s (List.mem_append_left _ mem)),old _ _ _ _⟩

end UMP.HI.Reverse
