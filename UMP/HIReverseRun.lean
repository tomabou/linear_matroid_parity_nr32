import UMP.HIReverseState
import UMP.HIRoundInvariant

/-!
# Numerical traces of the actual Grow and Blossom code

The two guarded cases concern only the proposed Step 2 and whether
the newly discovered real pair is a union of old blocks. The fork
case needs no mask hypothesis. The application of the synchronized
scan supplies a trace of the stopped matrix with exactly its dummies.
-/

namespace UMP.HI.Reverse
open Frozen Model

variable {V F : Type} [DecidableEq V] [Field F] [Fintype V]
  {O : Set V} {M : V → V → F} {s t : State V F} {ps : List (Pivot V)}
  {k : ℕ} {x y : V} {c : Config V} {P : State V F → Prop}

theorem Log.discover (h : Log O M s ps) (k : ℕ) {both : Bool}
    (whole : Whole s (c.pair y))
    (good : both = true → Check O c.base s (c.make s x y (c.pair y))) :
    ∃ qs, Log O M (c.discover s k x y both) qs := by
  cases both
  · refine ⟨ps,h.keep rfl rfl rfl ?_⟩
    intro i j e
    change (if c.pair y i then y else s.block i) = (if c.pair y j then y else s.block j)
    rw [whole i j e,e]
  · refine ⟨_,h.pivot (good rfl) (coherent_make whole) rfl rfl rfl ?_⟩
    intro i
    let d := c.make s x y (c.pair y)
    change (if d.inside i then d.bud else if c.pair y i then y else s.block i) =
      (if d.inside i then d.bud else s.block i)
    cases e : c.pair y i
    · simp
    · simp [d,Config.make,e]

theorem Log.merge (h : Log O M s ps) (k : ℕ)
    (good : ∀ f, s.fork x y = some f → f.left = f.right → ∀ g, f.high.head? = some g →
      Check O c.base s (c.make s f.left g (f.inside s))) :
    ∃ qs, Log O M (c.merge s k x y) qs := by
  rw [Config.merge]
  cases e : s.fork x y with
  | none => exact ⟨_,h⟩
  | some f =>
    by_cases eq : f.left = f.right
    · simp only [ite_eq_left eq]
      cases he : f.high.head? with
      | none => exact ⟨_,h⟩
      | some g =>
        have a := good f e eq g he
        have hw : Whole s (f.inside s) := fun _ _ e => f.whole s e
        exact ⟨_,h.pivot a (coherent_make hw) rfl rfl rfl (fun _ => rfl)⟩
    · simp only [ite_eq_right eq]
      refine ⟨_,h.keep rfl rfl rfl ?_⟩
      intro i j he
      change (if f.inside s i then s.bud f.left else s.block i) =
        (if f.inside s j then s.bud f.left else s.block j)
      rw [f.whole s he,he]

variable [DecidableEq F]

structure Rules (c : Config V) (P : State V F → Prop) (O : Set V) : Prop where
  grow : ∀ ⦃s k i j x y⦄, c.model.Growing P k i j s →
    i < (c.model (F := F)).width → j < (c.model (F := F)).inputs →
    c.model.vl s k i = some x → (c.model (F := F)).input j = some y →
    c.model.unseen s y = true → c.model.edge s x y = true →
    Whole s (c.pair y) ∧ (c.model.edge s x (c.mate y) = true →
      Check O c.base s (c.make s x y (c.pair y)))
  blossom : ∀ ⦃s k l i j x y⦄, c.model.Inspecting P k l i j s →
    k < l → l ≤ 2*k+1 → i < (c.model (F := F)).width → j < (c.model (F := F)).width →
    c.model.vl s l i = some x → c.model.vl s (2*k+1-l) j = some y →
    c.model.edge s x y = true → c.model.separate s x y = true →
    c.model.sameRoot s x y = true →
    ∀ f, s.fork x y = some f → f.left = f.right → ∀ g, f.high.head? = some g →
      Check O c.base s (c.make s f.left g (f.inside s))

theorem Rules.preserve (a : Rules c P O) (step : c.model.Mutation P s k t)
    (prior : ∃ ps, Log O M s ps) : ∃ qs, Log O M t qs := by
  obtain ⟨_,h⟩ := prior
  cases step with
  | grow g hi hj hx hy free arc =>
    obtain ⟨whole,good⟩ := a.grow g hi hj hx hy free arc
    exact h.discover k whole good
  | blossom g hk hl hi hj hx hy arc cross same =>
    exact h.merge k (a.blossom g hk hl hi hj hx hy arc cross same)

theorem Rules.stopped (a : Rules c P O) (law : c.model.Law P)
    (ok : P (c.start M)) (fit : c.model.Fits (c.start M))
    (stop : c.model.rounds k (c.start M) = .done t ∨ c.model.freeze k (c.start M) = .done t) :
    ∃ ps, Log O M t ps := by
  let Q := fun z => ∃ ps, Log O M z ps
  have keep : ∀ {s k t}, c.model.Mutation P s k t → Q s → Q t :=
    fun {_ _ _} step => a.preserve step
  have init : Q (c.start M) := ⟨_,Log.start _ _⟩
  rcases stop with pre | post
  · have got := (law.strengthen keep).rounds_spec ⟨ok,init⟩ fit k
    rw [pre] at got
    exact got.good.2
  · exact law.invariant ok fit keep init post

end UMP.HI.Reverse
