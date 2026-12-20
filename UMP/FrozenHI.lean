import UMP.FrozenPivot

/-!
# Local HI witnesses and their joint static soundness

This is the interface to the stopped search of §2.1–2.2. Its hypotheses
specify the local predecessor, stamping, and scheduling facts that have to
be supplied by a search implementation. None of the hypotheses assumes
the price identity, the determinant equality, or one crossing by a matching.
-/

namespace UMP.Frozen

open Finset

variable {V F : Type*}

/-- How the levels of a real pair were obtained. -/
inductive RealStamp (x y t : ℤ) : Prop where
  | forward (a : ℤ) (lo : x = a + 1) (hi : y = t - a)
  | backward (a : ℤ) (lo : y = a + 1) (hi : x = t - a)
  | middle (k : ℤ) (cut : t = 2*k + 1) (l : x = k+1) (r : y = k+1)

theorem RealStamp.level_sum {x y t : ℤ} (h : RealStamp x y t) : x + y = t+1 := by
  cases h <;> omega

/-- Edge classifications at the first merger or the final freeze.
The old/old case excludes the previous rounds' inspections. An upper or
tip contact uses the predecessor bound. A fresh or unseen endpoint uses
the last completed Grow round. -/
inductive Inspection (x y t : ℤ) : Prop where
  | old (hx : 0 ≤ x) (hy : 0 ≤ y) (odd : (x+y)%2 = 1)
      (skipped : ∀ j : ℤ, 0 ≤ j → 2*j+1 < t → x+y ≠ 2*j+1)
  | upperLeft (a : ℤ) (u : x = t-a) (order : a ≤ y)
  | upperRight (a : ℤ) (u : y = t-a) (order : a ≤ x)
  | newLeft (k : ℤ) (cut : t = 2*k+1) (new : x = k+1) (old : k ≤ y)
  | newRight (k : ℤ) (cut : t = 2*k+1) (new : y = k+1) (old : k ≤ x)
  | bothOpen (k : ℤ) (cut : t = 2*k+1) (a : k+1 ≤ x) (b : k+1 ≤ y)

theorem Inspection.bound {x y t : ℤ} (h : Inspection x y t) : t ≤ x+y := by
  cases h with
  | old hx hy odd skipped =>
    by_contra bad
    exact skipped ((x+y)/2) (by omega) (by omega) (by omega)
  | _ => omega

/-- An interior label stamped in round j with predecessor level a.
The input inequalities come from the subtree order and round order. -/
inductive RawLabel (p i f : ℤ) : Prop where
  | tip (a : ℤ) (lo : p ≤ a) (hi : a ≤ i) (level : f = a)
  | lower (a : ℤ) (lo : p ≤ a) (hi : a ≤ i) (level : f = a+1)
  | upper (a j : ℤ) (lo : p ≤ a) (hi : a ≤ j) (round : j ≤ i)
      (level : f = 2*j + 1 - a)

theorem RawLabel.range {p i f : ℤ} (h : RawLabel p i f) :
    p ≤ f ∧ f ≤ 2*i+1-p := by
  cases h <;> omega

namespace Chart

variable [DecidableEq V] {D : Chart V} {time : Finset V → ℤ}

/-- Local gap checks between consecutive nodes, before removing zero gaps. -/
structure Clock (D : Chart V) (time : Finset V → ℤ) : Prop where
  laminar : D.Laminar
  inhabited : ∀ H ∈ D.cuts, H.Nonempty
  top : ∀ H ∈ D.cuts, D.Top H →
    time H ≤ D.d ∧ time H = D.d - 2 * D.weight H
  parent : ∀ H ∈ D.cuts, ∀ P ∈ D.cuts, D.Parent H P →
    time H ≤ time P ∧ time H = time P - 2 * D.weight H

theorem Clock.node (h : D.Clock time) : ∀ H ∈ D.cuts, D.nodeTime H = time H :=
  h.laminar.time_of_gaps time h.inhabited (fun H hH ht => (h.top H hH ht).2)
    (fun H hH P hP hp => (h.parent H hH P hP hp).2)

theorem Clock.nonnegative (h : D.Clock time) : ∀ H ∈ D.cuts, 0 ≤ D.weight H := by
  intro H hH
  rcases h.laminar.top_or_parent (h.inhabited H hH) with ht | ⟨P,hP,hp⟩
  · have := h.top H hH ht
    omega
  · have := h.parent H hH P hP hp
    omega

/-- A local contact or pair's first common node, with its recorded time. -/
inductive StampedAt (D : Chart V) (time : Finset V → ℤ) (x y : V) : ℤ → Prop where
  | root (h : ∀ K ∈ D.cuts, ¬ (x ∈ K ∧ y ∈ K)) : StampedAt D time x y D.d
  | inner (H : Finset V) (h : D.LCA x y H) : StampedAt D time x y (time H)

theorem Clock.stamp (h : D.Clock time) (x y : V) :
    ∃ t, D.StampedAt time x y t := by
  rcases h.laminar.root_or_lca x y with r | ⟨H,hi⟩
  · exact ⟨_, .root r⟩
  · exact ⟨_, .inner H hi⟩

theorem StampedAt.time_eq {x y : V} {t : ℤ} (s : D.StampedAt time x y t)
    (h : D.Clock time) : D.deadline x y = t := by
  cases s with
  | root hr => exact root_deadline hr
  | inner H hi => exact hi.time.trans (h.node H hi.1)

/-- The cut is a complete union of the other dummy pairs plus the
tip of a named dummy. The same witness can be used at multiple cuts. -/
def TipCut (U : Finset (V × V)) (H : Finset V) : Prop :=
  ∃ e ∈ U, e.1 ∈ H ∧ e.2 ∉ H ∧ ∀ q ∈ U, q ≠ e → (q.1 ∈ H ↔ q.2 ∈ H)

theorem TipCut.boundary_one {U : Finset (V × V)} {H : Finset V} (h : TipCut U H) :
    boundary H U = 1 := by
  obtain ⟨e,he,hl,hr,others⟩ := h
  have eq : U.filter (Cross H) = {e} := by
    ext q
    simp only [mem_filter, mem_singleton]
    exact ⟨fun a => by
      by_contra ne
      exact a.2 (others q a.1 ne), fun r => r.symm ▸ ⟨he,fun heq => hr (heq.mp hl)⟩⟩
  simp [boundary,eq]

/-- Local evidence about the endpoints retained after the removal of
unsplit dummies. A dummy is ordered as (tip, bud) in the support. -/
structure Labels (D : Chart V) (time : Finset V → ℤ) (S : Support V) : Prop where
  cover : S.Covers
  source : ∀ x ∈ S.singles, D.level x = 0
  outside : ∀ H ∈ D.cuts, ∀ x ∈ S.singles, x ∉ H
  complete : ∀ H ∈ D.cuts, ∀ e ∈ S.real, e.1 ∈ H ↔ e.2 ∈ H
  tip : ∀ H ∈ D.cuts, 0 < D.weight H → TipCut S.dummy H
  real : ∀ e ∈ S.real, ∃ t, D.StampedAt time e.1 e.2 t ∧
    RealStamp (D.level e.1) (D.level e.2) t
  dummy : ∀ e ∈ S.dummy, ∃ t p, D.StampedAt time e.1 e.2 t ∧
    D.level e.1 = p ∧ D.level e.2 = t-p

variable {S : Support V}

theorem Labels.admissible (l : D.Labels time S) (h : D.Clock time) :
    D.positivePart.Admissible S := by
  refine ⟨l.cover, fun _ hH => (mem_filter.mp hH).2, l.source, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun H hH => l.outside H (mem_filter.mp hH).1
  · exact fun H hH e he bad => bad (l.complete H (mem_filter.mp hH).1 e he)
  · intro H hH
    obtain ⟨ha,hb⟩ := mem_filter.mp hH
    exact (l.tip H ha hb).boundary_one
  · intro e he
    obtain ⟨t,st,r⟩ := l.real e he
    change D.level e.1 + D.level e.2 - D.positivePart.deadline e.1 e.2 = 1
    rw [positivePart_deadline h.nonnegative, st.time_eq h, r.level_sum]
    omega
  · intro e he
    obtain ⟨t,p,st,ht,hb⟩ := l.dummy e he
    change D.level e.1 + D.level e.2 - D.positivePart.deadline e.1 e.2 = 0
    rw [positivePart_deadline h.nonnegative, st.time_eq h, ht, hb]
    omega

/-- The eligibility check for deleting one auxiliary pair. Orientation is
chosen so that the row and column belong to the correct matrix sides. -/
def Removable (D : Chart V) (time : Finset V → ℤ) (p : Pivot V) : Prop :=
  (∃ t, D.StampedAt time p.row p.col t ∧ D.level p.row + D.level p.col = t) ∧
  ∀ H ∈ D.cuts, Cross H (p.row, p.col) → D.weight H = 0

theorem Removable.neutral {p : Pivot V} (hp : D.Removable time p) (h : D.Clock time) :
    D.positivePart.Neutral p := by
  obtain ⟨⟨t,st,hs⟩,h0⟩ := hp
  constructor
  · change D.level p.row + D.level p.col - D.positivePart.deadline p.row p.col = 0
    rw [positivePart_deadline h.nonnegative, st.time_eq h, hs, sub_self]
  · intro H hH cross
    obtain ⟨hm,hw⟩ := mem_filter.mp hH
    exact hw.ne' (h0 H hm cross)

def Inspected [Zero F] (D : Chart V) (time : Finset V → ℤ) (A : V → V → F) : Prop :=
  ∀ x y, A x y ≠ 0 → ∃ t, D.StampedAt time x y t ∧ Inspection (D.level x) (D.level y) t

theorem Inspected.feasible [Zero F] {A : V → V → F}
    (hi : D.Inspected time A) (h : D.Clock time) : D.Feasible A := by
  intro x y hn
  obtain ⟨t,st,ev⟩ := hi x y hn
  change 0 ≤ D.level x + D.level y - D.deadline x y
  rw [st.time_eq h]
  exact sub_nonneg.mpr ev.bound

variable [Field F] {A : V → V → F} {ps : List (Pivot V)}

theorem Inspected.normalized (hi : D.Inspected time A) (h : D.Clock time)
    (hdel : ∀ p ∈ ps, D.Removable time p) : D.positivePart.Feasible (Pivot.run A ps) :=
  (positivePart_feasible h.nonnegative (hi.feasible h)).run
    (fun _ hH => (mem_filter.mp hH).2.le) (fun p hp => (hdel p hp).neutral h)

/-- Joint static reduction. The determinant on the left is the actual
restored original minor including all deleted dummies. Every nonzero
signed term in the reduced minor at equality crosses each positive cut
once. The first conjunct establishes the signed ratio even for zero minors. -/
theorem stopped_minor [Fintype V] {n s : ℕ} {L : Selection V (Fin n)}
    (h : D.Clock time) (l : D.Labels time S) (hi : D.Inspected time A)
    (hr : Pivot.Reverse A ps) (hdel : ∀ p ∈ ps, D.Removable time p)
    (hL : L.vertices = S.vertices) (hs : S.singles.card = 2*s) :
    (Pivot.block A ps L.row L.col).det =
      Pivot.factors A ps * (L.minor (Pivot.run A ps)).det ∧
    ((Pivot.block A ps L.row L.col).det ≠ 0 → s * D.d ≤ (S.real.card : ℤ)) ∧
    ((S.real.card : ℤ) = s * D.d →
      (L.minor (D.positivePart.keepTight (Pivot.run A ps))).det =
        (L.minor (Pivot.run A ps)).det ∧
      ∀ σ, L.term (Pivot.run A ps) σ ≠ 0 → ∀ H ∈ D.cuts, 0 < D.weight H →
        ∃! e, e ∈ L.edges σ ∧ Cross H e) := by
  have ha := l.admissible h
  have hf := hi.normalized h hdel
  refine ⟨hr.det_block L.row L.col, fun hn =>
    ha.det_bound hf hL hs ((hr.nonsingular_iff L.row L.col).mp hn), ?_⟩
  intro len
  refine ⟨ha.det_keepTight hf hL hs len, fun σ hσ H hH hw => ?_⟩
  have tight := (ha.term_equality hf hL hs hσ).2.mp len
  exact tight.unique_crossing (mem_filter.mpr ⟨hH, hw⟩)

end Chart
end UMP.Frozen
