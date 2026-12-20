import UMP.ShellLivePad

/-! # The shell equations, component names, split property and charges in one history -/

namespace UMP.Shell.Phase

open UMP.Connect UMP.Connect.Tower UMP.Restore
variable {K E X I R V U : Type} [Field K] [AddCommGroup X] [Module K X] [DecidableEq E]

open UMP.Shell.Bridge
variable {L : Layer K E X I (V ⊕ U)} {z y : Frame E X I (V ⊕ U) R}
    {G : Graph V U} {order : List U} {xs ys : List (Frame E X I (V ⊕ U) R)}

variable [Fintype R] [DecidableEq K] [Fintype I] [Fintype V] [DecidableEq V] [Fintype U]

def Layer.build (L : Layer K E X I (V ⊕ U)) (G : Graph V U) (order : List U)
    (xs : List (Frame E X I (V ⊕ U) R)) (z : Frame E X I (V ⊕ U) R) :=
  history G order (xs.map L.stage) (L.stage z)

def Layer.names (L : Layer K E X I (V ⊕ U)) (G : Graph V U) (order : List U)
    (xs : List (Frame E X I (V ⊕ U) R)) (z : Frame E X I (V ⊕ U) R) :=
  (L.build G order xs z).index.name ((L.stage z).graph G)

theorem Fits.names (h : Fits L z) (G : Graph V U) (hn : order.Nodup) (all : ∀ w, w ∈ order)
    (xs : List (Frame E X I (V ⊕ U) R)) :
    Names (L.real z.fixed G) (L.names G order xs z) := by
  rw [← h.graph G]
  exact (history_spec G hn all (xs.map L.stage) (L.stage z)).1.names

/-- A split cannot be undone, even after completely reindexing the directions. -/
theorem Fits.refine (h : Fits L z) (k : Fits L y) (pq : z.fixed ⊆ y.fixed)
    (G : Graph V U) (hn : order.Nodup) (all : ∀ w, w ∈ order)
    {a b : V ⊕ U} (eq : L.names G order ys y a = L.names G order ys y b) :
    L.names G order xs z a = L.names G order xs z b := by
  apply ((h.names G hn all xs).same a b).mpr
  intro f respect
  apply ((k.names G hn all ys).same a b).mp eq
  exact fun _ _ e => respect _ _ (Layer.real_back e pq)

/-- The probe and promotion bound depends on the initial universe
of possible direct contacts and spokes, even with parallel occurrences. -/
theorem Sequence.cost (s : Sequence L (xs ++ [z])) (G : Graph V U)
    (hn : order.Nodup) (all : ∀ w, w ∈ order) :
    (L.build G order xs z).cost ≤ 18*depth V*tickets G order := by
  have h := s.bound G order
  simp only [List.map_append,List.map_singleton] at h
  exact (history_spec G hn all (xs.map L.stage) (L.stage z)).2.2.2.trans
    ((Nat.mul_le_mul_left (9*depth V) h).trans_eq (by ring))

omit [Fintype R] [DecidableEq K] [Fintype I] [Fintype V] [DecidableEq V] [Fintype U] in
theorem Sequence.final (s : Sequence L (xs ++ [z])) : Fits L z :=
  s.fits _ (by simp)

theorem Sequence.verified (s : Sequence L (xs ++ [z])) (G : Graph V U)
    (hn : order.Nodup) (all : ∀ w, w ∈ order)
    (D : I → I → Prop) (sym : ∀ i j, D i j → D j i) (v : I → K) :
    let p := parts (history_spec G hn all (xs.map L.stage) (L.stage z)).1
    Names (L.real z.fixed G) (L.names G order xs z) ∧
    (L.equations z.fixed G D v ↔
      Beta.Summary (L.incoming z) v (fun b => Beta.Keeps D (L.incoming z) b ∧
        ∀ c, HubSafe (p.block c) (fun r => b r.1))
        (fun i => Beta.Flag D (L.incoming z) i ∨ ∃ r, r.1 = i ∧ p.flag (L.transfer z r))) ∧
    (L.build G order xs z).cost ≤ 18*depth V*tickets G order := by
  intro p
  refine ⟨s.final.names G hn all xs,?_,s.cost G hn all⟩
  exact (s.final.beta G D v).trans
    (padded_summary L z _ D sym ((L.stage z).raw G).symmetric p v)

end UMP.Shell.Phase
