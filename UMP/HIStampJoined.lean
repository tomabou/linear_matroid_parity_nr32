import UMP.HIStampRoster
import UMP.HIReverseJoined

/-!
# Recovering the current naming invariant from the operations

Strengthen the caller's invariant with the computed roster. Every arm
that reuses a bud needs just the old fact that the common block has
different stored tip and bud names. No hypothesis about the current
set of inserted pairs, previous pivots, or labels of the frozen table
is required.
-/

namespace UMP.HI.Config
open Model

variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {E : Finset (V × V)} {k : ℕ}
    {P : State V F → Prop}

/-- An inherited branch uses a nontrivial old block. -/
def Forked (c : Config V) (P : State V F → Prop) : Prop :=
  ∀ ⦃s x y f⦄, P s → s.fork x y = some f → c.Route s x y f →
    f.left ≠ f.right → s.tip f.left ≠ s.bud f.left

def tracked (c : Config V) (E : Finset (V × V)) (P : State V F → Prop) (s : State V F) :=
  P s ∧ c.Roster E s

theorem SearchTree.roster (tree : c.SearchTree P) (p : c.Lines E) (forked : c.Forked P)
    (step : c.model.Mutation P s k t) (n : c.Roster E s) : c.Roster E t := by
  have core := tree.table _ step.ready.good
  have sp := tree.inv.space _ step.ready.good
  cases step with
  | grow _ _ _ slot inp un edge => exact n.grow p core sp slot inp un edge
  | @blossom h i j x y a kh hh hi hj high low hit sep same =>
    obtain ⟨f,eq,r,branch⟩ := (tree.inv.shape a kh hh hi hj high low hit sep same).found
    change c.Roster E (c.merge s k x y)
    by_cases diff : f.left ≠ f.right
    · rw [reuse_eq diff eq]
      exact n.reuse p (tree.inheritBud a.good eq r diff)
        (n.aux.stored _ (forked a.good eq r diff))
    · obtain ⟨g,new⟩ := branch (not_not.mp diff)
      rw [new.merge eq]
      exact n.insert_arm p core sp r new (tree.quiet _ a.good)

theorem forget_roster (step : c.model.Mutation (c.tracked E P) s k t) :
    c.model.Mutation P s k t := by
  cases step with
  | grow a =>
    exact .grow ⟨a.good.1,a.fits,a.edge,a.free⟩ (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption)
  | blossom a =>
    exact .blossom ⟨⟨a.good.1,a.fits,a.edge,a.free⟩,a.cursor⟩ (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption)

theorem SearchTree.tracked (tree : c.SearchTree P) (p : c.Lines E) (forked : c.Forked P) :
    c.SearchTree (c.tracked E P) where
  table s h := tree.table s h.1
  quiet s h := tree.quiet s h.1
  inheritBud _ _ _ _ h := tree.inheritBud h.1
  inv := {
    core := fun s h => tree.inv.core s h.1
    space := fun s h => tree.inv.space s h.1
    shape := fun {_ _ _ _ _ _ _} a => tree.inv.shape ⟨⟨a.good.1,a.fits,a.edge,a.free⟩,a.cursor⟩
    safe := fun {_ _ _} m => ⟨tree.inv.safe (forget_roster m),
      tree.roster p forked (forget_roster m) m.ready.good.2⟩
  }

omit [Fintype V] [DecidableEq F] in
theorem Lines.names (p : c.Lines E) (forked : c.Forked P) :
    c.Names (c.tracked E P) E where
  lines := p
  links _ h := h.2.links
  bud _ _ _ _ h eq r ne := h.2.aux.stored _ (forked h.1 eq r ne)
  unique _ h := h.2.aux.unique
  disjoint := by
    intro s h e he q hq
    have z := h.2.aux.zero q hq
    obtain ⟨a,b⟩ := p.flags e he
    exact ⟨fun eq => Bool.noConfusion ((eq ▸ a : c.real q.2 = true).symm.trans z),
      fun eq => Bool.noConfusion ((eq ▸ b : c.real q.2 = true).symm.trans z)⟩

end UMP.HI.Config

namespace UMP.HI.Reverse
open Frozen Dictionary Augment

variable {F : Type} [Field F] [DecidableEq F] {n r k N : ℕ}
    {A : PairMatrix F r n} {s : UMP.Selection n} {Z : Finset (Fin r)}

theorem joined_tracked (h : Completed A s Z)
    {Q : State (Vertex n r (N+1)) F → Prop} {w : State (Vertex n r (N+1)) F}
    (tree : (setup s Z N).SearchTree Q)
    (forked : (setup s Z N).Forked Q)
    (ok : Q ((setup s Z N).start (padded h (N+1))))
    (stop : (setup s Z N).before (padded h (N+1)) k = .done w) :
    Result h (embed n r (N+1)) (setup s Z N) w k :=
  joined_padded h (tree.tracked setup_lines forked) (setup_lines.names forked)
    ⟨ok,Config.Roster.start _ _ _⟩ stop

end UMP.HI.Reverse
