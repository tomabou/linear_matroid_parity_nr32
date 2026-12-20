import UMP.ShellLiveFrame

/-! # A decreasing true contact graph, with no monotonicity requirement on individual rows -/

namespace UMP.Shell.Phase

open UMP.Connect UMP.Connect.Tower UMP.Restore
variable {K E X I R V U : Type} [Field K] [AddCommGroup X] [Module K X] [DecidableEq E]

variable {L : Layer K E X I (V ⊕ U)} {z y : Frame E X I (V ⊕ U) R}
    {G : Graph V U} {order : List U} {xs ys : List (Frame E X I (V ⊕ U) R)}

def Layer.test (L : Layer K E X I (V ⊕ U)) (P : Finset E) (x y : V ⊕ U) :=
  Coupled (L.ends x) (L.ends y) P (L.pair x y)

/-- Orientations match the stored contact occurrences. -/
def Layer.edge (L : Layer K E X I (V ⊕ U)) (P : Finset E) (G : Graph V U) :
    V ⊕ U → V ⊕ U → Prop
  | .inl v,.inl w => ((v,w) ∈ G.direct ∧ L.test P (.inl v) (.inl w)) ∨
    ((w,v) ∈ G.direct ∧ L.test P (.inl w) (.inl v))
  | .inl v,.inr w | .inr w,.inl v => v ∈ G.star w ∧ L.test P (.inr w) (.inl v)
  | .inr _,.inr _ => False

def Layer.real (L : Layer K E X I (V ⊕ U)) (P : Finset E) (G : Graph V U)
    (a b : V ⊕ U) := L.edge P G a b ∧ L.arrives P a ∧ L.arrives P b

theorem Layer.edge_back {a b : V ⊕ U} {P Q : Finset E} (e : L.edge Q G a b)
    (pq : P ⊆ Q) : L.edge P G a b := by
  cases a <;> cases b
  · rcases e with ⟨m,g⟩|⟨m,g⟩
    · exact .inl ⟨m,g.back pq⟩
    · exact .inr ⟨m,g.back pq⟩
  · exact ⟨e.1,e.2.back pq⟩
  · exact ⟨e.1,e.2.back pq⟩
  · exact e

theorem Layer.real_back {a b : V ⊕ U} {P Q : Finset E} (e : L.real Q G a b)
    (pq : P ⊆ Q) : L.real P G a b :=
  ⟨Layer.edge_back e.1 pq,Layer.arrives_back e.2.1 pq,Layer.arrives_back e.2.2 pq⟩

variable [Fintype R] [DecidableEq K]

def Layer.stage (L : Layer K E X I (V ⊕ U)) (z : Frame E X I (V ⊕ U) R) :
    Snapshot V U (I × R) K where
  mask := ⟨fun e => L.touch z (.inl e.1) (.inl e.2),fun w v => L.touch z (.inr w) (.inl v)⟩
  transfer := L.activeRows z

theorem Fits.adj (h : Fits L z) (G : Graph V U) :
    ((L.stage z).raw G).Adj = L.edge z.fixed G := by
  funext a b
  cases a <;> cases b <;>
    simp [Snapshot.raw,Layer.stage,Mask.clip,Graph.Adj,Layer.edge,Layer.test,h.touch]

variable [Fintype I]

theorem Fits.selected (h : Fits L z) (a : V ⊕ U) :
    Connect.selected (L.stage z).transfer a ↔ L.arrives z.fixed a := by
  rw [Connect.selected,decide_eq_true_iff]
  exact h.live a

theorem Fits.fades (h : Fits L z) (k : Fits L y) (pq : z.fixed ⊆ y.fixed) :
    Fades (L.stage z).live (L.stage y).live := by
  constructor
  · intro e a
    simp only [Snapshot.live,Bool.and_eq_true,k.selected,h.selected] at a ⊢
    exact ⟨⟨Layer.arrives_back a.1.1 pq,Layer.arrives_back a.1.2 pq⟩,
      h.loss k pq (.inl e.1) (.inl e.2) a.2⟩
  · intro w v a
    simp only [Snapshot.live,Bool.and_eq_true,k.selected,h.selected] at a ⊢
    exact ⟨Layer.arrives_back a.1 pq,Layer.arrives_back a.2.1 pq,
      h.loss k pq (.inr w) (.inl v) a.2.2⟩

theorem Fits.graph (h : Fits L z) (G : Graph V U) :
    ((L.stage z).graph G).Adj = L.real z.fixed G := by
  funext a b
  simp only [Snapshot.graph,Graph.restrict_adj,h.adj,h.selected,Layer.real]

/-- Only the commitment sets must grow. The direction tables can change throughout. -/
structure Sequence (L : Layer K E X I (V ⊕ U)) (xs : List (Frame E X I (V ⊕ U) R)) :
    Prop where
  fits : ∀ z ∈ xs, Fits L z
  grow : xs.Pairwise fun u v => u.fixed ⊆ v.fixed

theorem Sequence.bound (s : Sequence L xs) (G : Graph V U) (order : List U) :
    changes G order (off V U) ((xs.map L.stage).map Snapshot.live) ≤ 2*tickets G order := by
  apply changes_bound
  rw [List.map_map,List.pairwise_map]
  exact s.grow.imp_of_mem fun {u v} hu hv e => (s.fits u hu).fades (s.fits v hv) e

omit [DecidableEq K] [Fintype I] in
theorem Layer.fullSequence (L : Layer K E X I (V ⊕ U)) {ps : List (Finset E)}
    (grow : ps.Pairwise (· ⊆ ·)) : Sequence L (ps.map L.full) := by
  constructor
  · intro z hz
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    exact L.full_fits p
  · rw [List.pairwise_map]
    exact grow

end UMP.Shell.Phase
