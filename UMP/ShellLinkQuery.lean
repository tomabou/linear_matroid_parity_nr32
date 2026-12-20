import UMP.ShellLinkWitness

/-! # Live component and witness queries after a sequence of shell updates

Filter the actual contact lists both by their current mask and by
nonvanishing columns of the transfer matrix. The same computed index
supports the active hub test, the inactive flag, and a search for an
actual edge on which a value changes. The probe and promotion bound
does not include generating the filters, indexing records or queries.
-/

namespace UMP.Connect.Tower
open UMP.Shell.Bridge
variable {V W R K B : Type} [Field K] [DecidableEq K] [Fintype R]

structure Snapshot (V W R K : Type) where
  mask : Mask V W
  transfer : R → V ⊕ W → K

variable {s : Snapshot V W R K} {G : Graph V W}

def Snapshot.raw (s : Snapshot V W R K) (G : Graph V W) := s.mask.clip G

def Snapshot.live (s : Snapshot V W R K) : Mask V W where
  direct e := (selected s.transfer (.inl e.1) && selected s.transfer (.inl e.2)) &&
    s.mask.direct e
  star w x := selected s.transfer (.inr w) && (selected s.transfer (.inl x) && s.mask.star w x)

def Snapshot.graph (s : Snapshot V W R K) (G : Graph V W) :=
  (s.raw G).restrict (selected s.transfer)

theorem Snapshot.live_eq (s : Snapshot V W R K) (G : Graph V W) :
    s.live.clip G = s.graph G := by
  unfold graph raw Mask.clip Graph.restrict live
  simp only [List.filter_filter]
  congr 1
  funext w
  cases h : selected s.transfer (.inr w) <;> simp

omit [Fintype R] [DecidableEq K] in
theorem last_append (p : Mask V W) (xs : List (Mask V W)) (q : Mask V W) :
    lastMask p (xs ++ [q]) = q := by
  induction xs generalizing p with
  | nil => rfl
  | cons a t ih => exact ih a

variable [DecidableEq V] [Fintype V] {order : List W}

def history (G : Graph V W) (order : List W) (xs : List (Snapshot V W R K))
    (s : Snapshot V W R K) := run G order (xs.map Snapshot.live ++ [s.live])

variable [Fintype W]

theorem history_spec (G : Graph V W) (hn : order.Nodup) (all : ∀ w, w ∈ order)
    (xs : List (Snapshot V W R K)) (s : Snapshot V W R K) :
    let z := history G order xs s
    Maintains (s.graph G) z.index ∧
      Good (cap V) 0 z.index.view z.levels ∧ z.levels.length = depth V ∧
      z.cost ≤ 9*depth V*changes G order (off V W) (xs.map Snapshot.live ++ [s.live]) := by
  have h := run_spec G hn all (xs.map Snapshot.live ++ [s.live])
  rw [last_append,s.live_eq] at h
  exact h

/-- Every snapshot may have a different incidence mask and a different
numerical table. Neither the component names nor their correctness are inputs. -/
theorem verified [LinearOrder R] [DecidableEq B] (G : Graph V W)
    (hn : order.Nodup) (all : ∀ w, w ∈ order)
    (xs : List (Snapshot V W R K)) (s : Snapshot V W R K)
    (color : R → B) (u : V ⊕ W → K) (f : V ⊕ W → B) :
    let z := history G order xs s
    let h := (history_spec G hn all xs s).1
    Names (active (s.raw G).Adj s.transfer) (z.index.name (s.graph G)) ∧
      (Safe (s.raw G).Adj s.transfer color ↔ ∀ c, HubSafe ((parts h).block c) color) ∧
      (Hit (s.raw G).Adj s.transfer u ↔ (parts h).flag u) ∧
      Answer (s.graph G) f (locate z.index (s.graph G) order f) ∧
      z.cost ≤ 9*depth V*changes G order (off V W) (xs.map Snapshot.live ++ [s.live]) := by
  intro z h
  exact ⟨active_names h,Connect.active_exact h color,Connect.inactive_exact h u,
    locate_spec h all f,(history_spec G hn all xs s).2.2.2⟩

end UMP.Connect.Tower
