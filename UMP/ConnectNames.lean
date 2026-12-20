import UMP.ConnectCover

/-!
# Exact component labels for the full contact graph

Vertices outside the cover read their first neighbor's component,
or name themselves when isolated. Every constant-on-edges test has
the same value at a vertex and its computed representative.
-/

namespace UMP.Connect

variable {U V W : Type}

/-- A certificate that labels identify exactly the cut components of E. -/
structure Names (E : U → U → Prop) (rep : U → U) : Prop where
  edge : ∀ x y, E x y → rep x = rep y
  cut : ∀ f : U → Prop, (∀ x y, E x y → f x = f y) → ∀ x, f x = f (rep x)

variable {E : U → U → Prop} {rep : U → U}

theorem Names.root (h : Names E rep) (x : U) : rep (rep x) = rep x := by
  have he := h.cut (fun y => rep y = rep x)
    (fun u v hu => congrArg (· = rep x) (h.edge u v hu)) x
  exact Eq.mp he rfl

theorem Names.same (h : Names E rep) (x y : U) :
    rep x = rep y ↔ ∀ f : U → Prop, (∀ a b, E a b → f a = f b) → f x = f y := by
  constructor
  · intro he f hf
    rw [h.cut f hf x,h.cut f hf y,he]
  · intro hf
    exact Eq.mp (hf (fun z => rep x = rep z)
      (fun a b hab => congrArg (rep x = ·) (h.edge a b hab))) rfl

/-- Use actual contacts whose two endpoints are both selected by q. -/
def Graph.restrict (G : Graph V W) (q : V ⊕ W → Bool) : Graph V W where
  direct := G.direct.filter fun e => q (.inl e.1) && q (.inl e.2)
  star w := if q (.inr w) then (G.star w).filter (fun x => q (.inl x)) else []

theorem Graph.restrict_adj (G : Graph V W) (q : V ⊕ W → Bool) (x y : V ⊕ W) :
    (G.restrict q).Adj x y ↔ G.Adj x y ∧ q x = true ∧ q y = true := by
  cases x <;> cases y <;> simp [Graph.restrict,Graph.Adj] <;> grind

variable [DecidableEq V]

def Index.name (s : Index V) (G : Graph V W) : V ⊕ W → V ⊕ W
  | .inl x => .inl (label s.view.tree x)
  | .inr w =>
    match G.star w with
    | [] => .inr w
    | x::_ => .inl (label s.view.tree x)

variable [Fintype W] {s : Index V} {G : Graph V W}

/-- Adjacencies of the compressed path can be lifted to two original contacts. -/
theorem Maintains.expand (h : Maintains G s) {e : Edge V} (he : e ∈ s.view.edges) :
    G.Adj (.inl e.1) (.inl e.2) ∨
    ∃ w, G.Adj (.inl e.1) (.inr w) ∧ G.Adj (.inr w) (.inl e.2) := by
  rcases (h.witness e).mp he with hd|⟨w,hw⟩
  · exact .inl (.inl hd)
  · exact .inr ⟨w,path_mem hw⟩

theorem Maintains.path_quiet (h : Maintains G s) (w : W) :
    Quiet (path (G.star w)) (label s.view.tree) := by
  intro e he
  exact reach_iff.mp (h.valid.valid.reach.mp (Reach.edge ((h.witness e).mpr (.inr ⟨w,he⟩))))

theorem Maintains.spoke (h : Maintains G s) {w : W} {x : V} (hx : x ∈ G.star w) :
    s.name G (.inl x) = s.name G (.inr w) := by
  have hp := h.path_quiet w
  dsimp only [Index.name]
  cases he : G.star w with
  | nil => rw [he] at hx; contradiction
  | cons a t =>
    rw [he] at hx hp
    exact congrArg Sum.inl (quiet_head hp x hx)

theorem Maintains.names (h : Maintains G s) : Names G.Adj (s.name G) := by
  constructor
  · rintro (x|u) (y|v) he
    · have same (e : Edge V) (he : e ∈ G.direct) :
          s.name G (.inl e.1) = s.name G (.inl e.2) :=
        congrArg Sum.inl (reach_iff.mp
          (h.valid.valid.reach.mp (Reach.edge ((h.witness e).mpr (.inl he)))))
      exact Or.elim he (same (x,y)) (fun hh => (same (y,x) hh).symm)
    · exact h.spoke he
    · exact (h.spoke he).symm
    · contradiction
  · intro f hf
    have hq : Quiet s.view.edges (fun x => f (.inl x)) := by
      intro e he
      rcases h.expand he with hd|⟨w,ha,hb⟩
      · exact hf _ _ hd
      · exact (hf _ _ ha).trans (hf _ _ hb)
    have hc (x : V) : f (.inl x) = f (.inl (label s.view.tree x)) :=
      (h.valid.valid.reach.mpr (reach_label _ _)) _ hq
    rintro (x|w)
    · exact hc x
    · dsimp only [Index.name]
      cases he : G.star w with
      | nil => rfl
      | cons x xs =>
        have ha : G.Adj (.inr w) (.inl x) := by simp [Graph.Adj,he]
        exact (hf _ _ ha).trans (hc x)

end UMP.Connect
