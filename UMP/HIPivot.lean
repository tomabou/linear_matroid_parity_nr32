import UMP.FrozenMerge

/-!
# An executable blossom insertion and its edge changes

Hamada–Iwata, §4.2, Step 2. All vertices, including reserved dummy
positions, have names in the same type. The matrix has zeros outside
the row-by-column region. The side of a reserved name is the side it
will occupy after the pivot. We derive the undirected adjacency facts
from the entries, including both orientations and cancellations.
-/

namespace UMP.HI
open Frozen

variable {V F : Type*} [Field F] {A : V → V → F} {x y : V}

/-- The graph forgets which endpoint was the row. -/
def Adj (A : V → V → F) (x y : V) : Prop := A x y ≠ 0 ∨ A y x ≠ 0

theorem Adj.symm (h : Adj A x y) : Adj A y x := Or.symm h

def edge [DecidableEq F] (A : V → V → F) (x y : V) : Bool :=
  A x y != 0 || A y x != 0

theorem edge_iff [DecidableEq F] : edge A x y = true ↔ Adj A x y := by
  simp [edge,Adj]

def Bipartite (base : V → Bool) (A : V → V → F) : Prop :=
  ∀ x y, A x y ≠ 0 → base x = true ∧ base y = false

variable {base : V → Bool}

theorem Bipartite.row (h : Bipartite base A) (hx : base x = true) :
    Adj A x y ↔ A x y ≠ 0 :=
  ⟨fun e => e.resolve_right (fun h' => Bool.noConfusion (hx.symm.trans (h y x h').2)), Or.inl⟩

theorem Bipartite.col (h : Bipartite base A) (hx : base x = false) :
    Adj A x y ↔ A y x ≠ 0 :=
  ⟨fun e => e.resolve_left (fun h' => Bool.noConfusion (hx.symm.trans (h x y h').1)), Or.inr⟩

theorem Bipartite.flip (h : Bipartite base A) (e : Adj A x y) : base x ≠ base y := by
  rintro eq
  rcases e with a | a
  · exact Bool.noConfusion ((h x y a).1.symm.trans (eq.trans (h x y a).2))
  · exact Bool.noConfusion ((h y x a).1.symm.trans (eq.symm.trans (h y x a).2))

/-- The mask includes both fresh positions; g is retired at this step. -/
structure Step2 (V : Type*) where
  c : V
  g : V
  bud : V
  tip : V
  inside : V → Bool
  tipRow : Bool

namespace Step2

variable (s : Step2 V)

def old (x : V) := x ≠ s.bud ∧ x ≠ s.tip

def copy : Insertion V V :=
  ⟨if s.tipRow then s.c else s.g, if s.tipRow then s.g else s.c,
    s.inside, s.inside, s.tipRow⟩

def pivot : Pivot V :=
  ⟨if s.tipRow then s.tip else s.bud, if s.tipRow then s.bud else s.tip, s.tipRow⟩

def after [DecidableEq V] (A : V → V → F) := s.copy.update s.pivot A

/-- The check uses only the previous matrix and the proposed names,
directions and merger mask. No condition concerns any entry after pivoting. -/
structure Valid (base : V → Bool) (A : V → V → F) : Prop where
  bip : Bipartite base A
  arc : Adj A s.c s.g
  pred : s.inside s.c = false
  gone : s.inside s.g = true
  b : s.inside s.bud = true
  t : s.inside s.tip = true
  side : base s.c = s.tipRow
  sideB : base s.bud = !s.tipRow
  sideT : base s.tip = s.tipRow
  emptyB : ∀ x, ¬ Adj A s.bud x
  emptyT : ∀ x, ¬ Adj A s.tip x

variable {s}

theorem Valid.old_of_adj (h : s.Valid base A) (e : Adj A x y) : s.old x :=
  ⟨fun hx => h.emptyB y (hx ▸ e), fun hx => h.emptyT y (hx ▸ e)⟩

theorem Valid.old_g (h : s.Valid base A) : s.old s.g := h.old_of_adj h.arc.symm

theorem Valid.old_c (h : s.Valid base A) : s.old s.c := h.old_of_adj h.arc

theorem Valid.sideG (h : s.Valid base A) : base s.g = !s.tipRow := by
  have n := h.bip.flip h.arc
  rw [h.side] at n
  cases he : s.tipRow <;> cases he' : base s.g <;> simp_all

theorem Valid.ins (h : s.Valid base A) : s.copy.Valid A := by
  refine ⟨?_,?_,?_⟩
  · cases e : s.tipRow <;> simp [copy,e,h.pred,h.gone]
  · cases e : s.tipRow <;> simp [copy,e,h.pred,h.gone]
  · cases e : s.tipRow
    · simpa [copy,e] using (h.bip.col (h.side.trans e)).mp h.arc
    · simpa [copy,e] using (h.bip.row (h.side.trans e)).mp h.arc

theorem Valid.row (h : s.Valid base A) : base s.pivot.row = true := by
  cases e : s.tipRow <;> simp [pivot,e,h.sideB,h.sideT]

theorem Valid.col (h : s.Valid base A) : base s.pivot.col = false := by
  cases e : s.tipRow <;> simp [pivot,e,h.sideB,h.sideT]

theorem old.row (hx : s.old x) : x ≠ s.pivot.row := by
  cases e : s.tipRow <;> simp [pivot,e,hx.1,hx.2]

theorem old.col (hx : s.old x) : x ≠ s.pivot.col := by
  cases e : s.tipRow <;> simp [pivot,e,hx.1,hx.2]

variable [DecidableEq V]

theorem Valid.preserved (h : s.Valid base A) : Bipartite base (s.after A) := by
  intro i j he
  unfold after Insertion.update at he
  by_cases r : i = s.pivot.row
  · subst i
    by_cases d : j = s.pivot.col
    · exact ⟨h.row,d.symm ▸ h.col⟩
    · simp only [ite_true,ite_eq_right d] at he
      exact ⟨h.row,(h.bip _ _ ((s.copy.contact_row A h.ins j).mp he).2).2⟩
  · by_cases d : j = s.pivot.col
    · subst j
      simp only [ite_true,ite_eq_right r] at he
      exact ⟨(h.bip _ _ ((s.copy.contact_col A h.ins i).mp he).2).1,h.col⟩
    · simp only [ite_eq_right r,ite_eq_right d] at he
      by_cases oldEntry : A i j ≠ 0
      · exact h.bip _ _ oldEntry
      · obtain ⟨_,_,a,b⟩ := s.copy.new_edge A (not_not.mp oldEntry) he
        exact ⟨(h.bip _ _ a).1,(h.bip _ _ b).2⟩

theorem old_old (hx : s.old x) (hy : s.old y) :
    s.after A x y = s.copy.insert A (some x) (some y) := by
  simp [after,Insertion.update,hx.row,hy.col]

theorem same (hx : s.old x) (hy : s.old y) (eq : s.inside x = s.inside y) :
    s.after A x y = A x y :=
  (old_old hx hy).trans (s.copy.same_side A eq)

/-- The orientation of a changed old contact from inside to outside. -/
def Cause (s : Step2 V) (A : V → V → F) (x y : V) : Prop :=
  s.inside x = true ∧ s.inside y = false ∧ Adj A x s.c ∧ Adj A s.g y

theorem changed (hx : s.old x) (hy : s.old y) (diff : s.after A x y ≠ A x y) :
    s.Cause A x y ∨ s.Cause A y x := by
  rw [old_old hx hy] at diff
  have h := s.copy.changed A diff
  cases e : s.tipRow <;> simp only [copy,e,Bool.not_true,Bool.not_false,ite_true,
    Bool.false_eq_true,ite_false] at h
  · exact .inl ⟨h.1,h.2.1,.inl h.2.2.1,.inl h.2.2.2⟩
  · exact .inr ⟨h.2.1,h.1,.inr h.2.2.2,.inr h.2.2.1⟩

/-- HI Lemma 4.2 includes *deletions* as well as additions. -/
theorem edge_change (diff : ¬ (Adj (s.after A) x y ↔ Adj A x y)) :
    ¬s.old x ∨ ¬s.old y ∨ s.Cause A x y ∨ s.Cause A y x := by
  by_cases hx : s.old x
  · by_cases hy : s.old y
    · right; right
      by_cases a : s.after A x y = A x y
      · have b : s.after A y x ≠ A y x := fun he => diff (by rw [Adj,Adj,a,he])
        exact (changed hy hx b).symm
      · exact changed hx hy a
    · exact .inr (.inl hy)
  · exact .inl hx

theorem added (hx : s.old x) (hy : s.old y) (new : Adj (s.after A) x y)
    (was : ¬Adj A x y) : s.Cause A x y ∨ s.Cause A y x :=
  ((edge_change (fun e => was (e.mp new))).resolve_left (not_not.mpr hx)).resolve_left
    (not_not.mpr hy)

theorem removed (was : Adj A x y) (new : ¬Adj (s.after A) x y) (h : s.Valid base A) :
    s.Cause A x y ∨ s.Cause A y x :=
  ((edge_change (fun e => new (e.mpr was))).resolve_left
    (not_not.mpr (h.old_of_adj was))).resolve_left (not_not.mpr (h.old_of_adj was.symm))

end Step2
end UMP.HI
