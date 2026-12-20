import UMP.HIRoundStamp

/-!
# From executed round scans to all-edge inspection at the frozen chart

An endpoint can be old, an unseen input, or a pending upper endpoint
whose predecessor level is known. The relation Contact describes the
representation of root edges in the search state. Internal edges are
matched with their first-cut records. There are no end-of-round level
inequalities among the assumptions on previously labeled edges.
-/

namespace UMP.HI.Model
open Frozen

variable {S V F : Type} {m : Model S V} {P : S → Prop} {s t : S} {k : ℕ}

inductive Status where
  | old (level : ℕ)
  | unseen (input : ℕ)
  | pending (predecessor : ℕ)
  deriving Repr, DecidableEq

def Status.price (k : ℕ) : Status → ℤ
  | .old p => p
  | .unseen _ => (k:ℤ)+1
  | .pending a => 2*(k:ℤ)+1-a

def Status.valid (k : ℕ) : Status → Prop
  | .pending a => a ≤ k
  | _ => True

/-- One of the live lower-scan positions is this very edge. -/
def UnseenEdge (m : Model S V) (s : S) (x y : V) (p j : ℕ) :=
  ∃ i, m.vl s p i = some x ∧ m.input j = some y ∧ m.Free s p i j

/-- For a pending–old contact the remaining local fact is the
predecessor comparison (SO1). When both endpoints are waiting, no
additional fact is required. -/
def Contact (m : Model S V) (s : S) (x y : V) : Status → Status → Prop
  | .old p, .old q => m.Visible s x y p q
  | .old p, .unseen j => m.UnseenEdge s x y p j
  | .unseen j, .old p => m.UnseenEdge s y x p j
  | .old p, .pending a => a ≤ p
  | .pending a, .old p => a ≤ p
  | _, _ => True

theorem Contact.inspect {x y : V} {u v : Status} (c : m.Contact s x y u v)
    (hu : u.valid k) (hv : v.valid k) (g : m.Ready P k s) :
    Inspection (Status.price k u) (Status.price k v) (2*(k:ℤ)+1) := by
  cases u <;> cases v <;> simp only [Status.price,Status.valid,Contact] at *
  · exact c.old g.fits g.edge
  · obtain ⟨_,_,_,e⟩ := c
    exact .newRight k rfl rfl (by exact_mod_cast g.free _ _ _ e)
  · rename_i p a
    exact .upperRight a rfl (by exact_mod_cast c)
  · obtain ⟨_,_,_,e⟩ := c
    exact .newLeft k rfl rfl (by exact_mod_cast g.free _ _ _ e)
  · exact .bothOpen k rfl le_rfl le_rfl
  · exact .bothOpen k rfl le_rfl (by omega)
  · rename_i a p
    exact .upperLeft a rfl (by exact_mod_cast c)
  · exact .bothOpen k rfl (by omega) le_rfl
  · exact .bothOpen k rfl (by omega) (by omega)

/-- The only static data asked of the extraction are its actual stamped
coordinates, log lookups, and local contact representation. -/
structure Extraction (m : Model S V) (L : Log S V) (t : S) (k : ℕ)
    [Zero F] (D : Chart V) (time : Finset V → ℤ) (B : V → V → F) where
  status : V → Status
  valid : ∀ x, (status x).valid k
  deadline : D.d = 2*(k:ℤ)+1
  level : ∀ x, D.level x = Status.price k (status x)
  outer : ∀ x y, B x y ≠ 0 → (∀ H ∈ D.cuts, ¬(x ∈ H ∧ y ∈ H)) →
    m.Contact t x y (status x) (status y)
  inner : ∀ x y, B x y ≠ 0 → ∀ H, D.LCA x y H →
    ∃ p q a, L t x y p q a ∧ D.level x = p ∧ D.level y = q ∧ time H = 2*(a:ℤ)+1

variable [Zero F] [DecidableEq V] {L : Log S V}
  {D : Chart V} {time : Finset V → ℤ} {B : V → V → F}

theorem Extraction.inspected (d : m.Extraction L t k D time B)
    (lam : D.Laminar) (r : m.Ready P k t) (log : Certified L t) :
    D.Inspected time B := by
  intro x y e
  rcases lam.root_or_lca x y with outer | ⟨H,hi⟩
  · refine ⟨_,.root outer,?_⟩
    rw [d.deadline,d.level x,d.level y]
    exact (d.outer x y e outer).inspect (d.valid x) (d.valid y) r
  · obtain ⟨p,q,a,h,hx,hy,ht⟩ := d.inner x y e H hi
    refine ⟨_,.inner H hi,?_⟩
    rw [hx,hy,ht]
    exact log _ _ _ _ _ h

theorem Law.inspected (law : m.Law P) (ok : P s) (f : m.Fits s)
    (records : m.Records P L) (empty : ∀ x y p q a, ¬L s x y p q a)
    (endRun : m.freeze k s = .done t) (d : m.Extraction L t k D time B)
    (lam : D.Laminar) : D.Inspected time B := by
  have h := law.stopped ok f endRun
  have r : m.Ready P k t :=
    ⟨h.good,h.fits,h.edge,fun _ _ _ h' => (Nat.le_succ k).trans (h.free _ _ _ h')⟩
  exact d.inspected lam r (law.certified ok f records empty endRun)

theorem Law.feasible (law : m.Law P) (ok : P s) (f : m.Fits s)
    (records : m.Records P L) (empty : ∀ x y p q a, ¬L s x y p q a)
    (endRun : m.freeze k s = .done t) (d : m.Extraction L t k D time B)
    (clock : D.Clock time) : D.Feasible B :=
  (law.inspected ok f records empty endRun d clock.laminar).feasible clock

end UMP.HI.Model
