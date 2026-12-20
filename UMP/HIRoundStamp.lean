import UMP.HIRoundScan

/-!
# Carrying first-cut stamps through the synchronized sweep

Any auxiliary invariant proved at the two guarded mutations is preserved
by the whole scheduler. Use it to retain the first-cut data of a contact.
A previously labeled edge admitted to the stamp log needs only its two
addresses in the live queues and its pre-merger adjacency. In particular
no evidence of prior failed inspections is asked from the updater.
-/

namespace UMP.HI.Model
open Frozen

variable {S V : Type} {m : Model S V} {P Q : S → Prop} {s t : S} {k : ℕ}

/-- The actual two mutations, abstracting away the intervening loop indices. -/
inductive Mutation (m : Model S V) (P : S → Prop) (s : S) (k : ℕ) : S → Prop where
  | grow {i j : ℕ} {u v : V} (stage : m.Growing P k i j s)
      (hi : i < m.width) (hj : j < m.inputs)
      (hu : m.vl s k i = some u) (hv : m.input j = some v)
      (free : m.unseen s v = true) (edge : m.edge s u v = true) :
      Mutation m P s k (m.discover s k u v (m.edge s u (m.mate v)))
  | blossom {h i j : ℕ} {u v : V} (stage : m.Inspecting P k h i j s)
      (hk : k < h) (hh : h ≤ 2*k+1) (hi : i < m.width) (hj : j < m.width)
      (hu : m.vl s h i = some u) (hv : m.vl s (2*k+1-h) j = some v)
      (edge : m.edge s u v = true) (cross : m.separate s u v = true)
      (same : m.sameRoot s u v = true) :
      Mutation m P s k (m.merge s k u v)

theorem Mutation.ready (step : m.Mutation P s k t) : m.Ready P k s := by
  cases step with
  | grow g =>
    refine ⟨g.good,g.fits,g.edge,?_⟩
    intro p a b e
    have := g.free _ _ _ e
    omega
  | blossom g =>
    exact ⟨g.good,g.fits,g.edge,fun _ _ _ e => (Nat.le_succ k).trans (g.free _ _ _ e)⟩

theorem Law.strengthen (law : m.Law P)
    (safe : ∀ {s k t}, m.Mutation P s k t → Q s → Q t) : m.Law (fun s => P s ∧ Q s) where
  grow := by
    intro s k i j u v stage hi hj hu hv free edge
    have g : m.Growing P k i j s := ⟨stage.good.1,stage.fits,stage.edge,stage.free⟩
    obtain ⟨a,b,c⟩ := law.grow g hi hj hu hv free edge
    exact ⟨⟨a,safe (.grow g hi hj hu hv free edge) stage.good.2⟩,b,c⟩
  shrink := by
    intro s k h i j u v stage hk hh hi hj hu hv edge cross same
    have g : m.Inspecting P k h i j s :=
      ⟨⟨stage.good.1,stage.fits,stage.edge,stage.free⟩,stage.cursor⟩
    obtain ⟨a,b,c⟩ := law.shrink g hk hh hi hj hu hv edge cross same
    exact ⟨⟨a,safe (.blossom g hk hh hi hj hu hv edge cross same) stage.good.2⟩,b,c⟩

theorem Law.invariant (law : m.Law P) (ok : P s) (f : m.Fits s)
    (safe : ∀ {s k t}, m.Mutation P s k t → Q s → Q t)
    (init : Q s) (endRun : m.freeze k s = .done t) : Q t :=
  ((law.strengthen safe).stopped ⟨ok,init⟩ f endRun).good.2

/-- An edge between nonretired, non-tip vertices of different complete
blocks before they merge. The edge is passed in either matrix direction. -/
def Visible (m : Model S V) (s : S) (x y : V) (p q : ℕ) : Prop :=
  ∃ i j, m.vl s p i = some x ∧ m.vl s q j = some y ∧
    (m.Edge s p i q j ∨ m.Edge s q j p i)

theorem Visible.old {x y : V} {p q : ℕ} (e : m.Visible s x y p q)
    (fit : m.Fits s) (ok : m.Bound s k) :
    Inspection (p:ℤ) (q:ℤ) (2*(k:ℤ)+1) := by
  obtain ⟨i,j,_,_,h⟩ := e
  have both : (p+q)%2 = 1 ∧ 2*k+1 ≤ p+q := by
    rcases h with h|h
    · exact ⟨(fit.edge _ _ _ _ h).2.2,ok _ _ _ _ h⟩
    · rw [add_comm p q]
      exact ⟨(fit.edge _ _ _ _ h).2.2,ok _ _ _ _ h⟩
  exact .old (by omega) (by omega) (by omega) (by intros; omega)

/-- Immediate and ordinary mergers use the same complementary labels
for a tip contact. The upper-end cases record the raw predecessor and
its comparison with the opposite endpoint. -/
inductive Birth (m : Model S V) (s : S) (k : ℕ) (x y : V) : ℕ → ℕ → Prop where
  | visible {p q} (old : m.Visible s x y p q) : Birth m s k x y p q
  | upperLeft (a q : ℕ) (pre : a ≤ k) (so : a ≤ q) : Birth m s k x y (2*k+1-a) q
  | upperRight (p a : ℕ) (pre : a ≤ k) (so : a ≤ p) : Birth m s k x y p (2*k+1-a)
  | immediate : Birth m s k x y (k+1) (k+1)

theorem Birth.inspection {x y : V} {p q : ℕ} (e : m.Birth s k x y p q)
    (rt : m.Ready P k s) : Inspection (p:ℤ) (q:ℤ) (2*(k:ℤ)+1) := by
  cases e with
  | visible old => exact old.old rt.fits rt.edge
  | upperLeft a q => exact .upperLeft a (by omega) (by omega)
  | upperRight p a => exact .upperRight a (by omega) (by omega)
  | immediate => exact .bothOpen k rfl (by omega) (by omega)

/-- The log may be reconstructed in the proof and need not be materialized.
The three indices are the two permanent levels and the first common
cut's creation round. -/
abbrev Log (S V : Type) := S → V → V → ℕ → ℕ → ℕ → Prop

def Certified (L : Log S V) (s : S) : Prop :=
  ∀ x y p q a, L s x y p q a → Inspection (p:ℤ) (q:ℤ) (2*(a:ℤ)+1)

def Records (m : Model S V) (P : S → Prop) (L : Log S V) : Prop :=
  ∀ ⦃s k t⦄, m.Mutation P s k t → ∀ x y p q a, L t x y p q a →
    L s x y p q a ∨ (a = k ∧ m.Birth s k x y p q)

theorem Law.certified (law : m.Law P) (ok : P s) (f : m.Fits s)
    {L : Log S V} (records : m.Records P L)
    (empty : ∀ x y p q a, ¬L s x y p q a)
    (endRun : m.freeze k s = .done t) : Certified L t := by
  apply law.invariant (Q := Certified L) ok f _ _ endRun
  · intro r j u e h x y p q a mem
    rcases records e x y p q a mem with hm | ⟨rfl,he⟩
    · exact h _ _ _ _ _ hm
    · exact he.inspection e.ready
  · exact fun x y p q a h => (empty x y p q a h).elim

end UMP.HI.Model
