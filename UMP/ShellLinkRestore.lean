import UMP.ShellLinkQuery

/-! # Component-local ratio and cold-column witness recovery (§7.3)

A lookup in one component must not accidentally return an edge
elsewhere. Give all vertices outside the requested component the
same extra label. At a cold column use an actual neighboring live
column and a current nonzero row to recover a triangular minor.
-/

namespace UMP.Connect.Tower
open UMP.Restore UMP.Shell.Bridge
variable {V W B K R : Type} [DecidableEq V] [DecidableEq W] [Fintype W]
    {s : Index V} {G : Graph V W} {i j : V ⊕ W} {order : List W}

def within [DecidableEq B] (s : Index V) (G : Graph V W) (order : List W)
    (i : V ⊕ W) (f : V ⊕ W → B) :=
  locate s G order (fun x => if s.name G x = s.name G i then some (f x) else none)

theorem within_spec [DecidableEq B] (h : Maintains G s) (all : ∀ w, w ∈ order)
    (same : s.name G i = s.name G j) (f : V ⊕ W → B) (ne : f i ≠ f j) :
    ∃ e, within s G order i f = some e ∧ G.Adj e.1 e.2 ∧
      s.name G e.1 = s.name G i ∧ s.name G e.2 = s.name G i ∧ f e.1 ≠ f e.2 := by
  let g := fun x => if s.name G x = s.name G i then some (f x) else none
  have ng : g i ≠ g j := by simp [g,same,ne]
  obtain ⟨e,eq,adj,diff⟩ := locate_complete h all same ng
  have matchName := h.names.edge _ _ adj
  have left : s.name G e.1 = s.name G i := by
    by_contra no
    have no' : s.name G e.2 ≠ s.name G i := fun he => no (matchName.trans he)
    simp [g,no,no'] at diff
  have right := matchName.symm.trans left
  exact ⟨e,eq,adj,left,right,by simpa [g,left,right] using diff⟩

variable [Field K] [DecidableEq K] {a c : V ⊕ W → K}

/-- Lift a nonzero minor on two possibly non-adjacent columns to
one on a genuine edge, with the same two rows. -/
theorem ratio_edge (h : Maintains G s) (all : ∀ w, w ∈ order)
    (same : s.name G i = s.name G j) (nonzero : ∀ x, s.name G x = s.name G i → c x ≠ 0)
    (test : minor a c i j ≠ 0) :
    ∃ e, within s G order i (fun x => a x / c x) = some e ∧ G.Adj e.1 e.2 ∧
      s.name G e.1 = s.name G i ∧ minor a c e.1 e.2 ≠ 0 := by
  have ne := (ratios_differ (a := a) (nonzero i rfl) (nonzero j same.symm)).mpr test
  obtain ⟨e,eq,adj,left,right,diff⟩ :=
    within_spec h all same (fun x => a x / c x) ne
  exact ⟨e,eq,adj,left,(ratios_differ (nonzero _ left) (nonzero _ right)).mp diff⟩

def adjacent (G : Graph V W) : V ⊕ W → V ⊕ W → Bool
  | .inl x,.inl y => decide ((x,y) ∈ G.direct ∨ (y,x) ∈ G.direct)
  | .inl x,.inr w => decide (x ∈ G.star w)
  | .inr w,.inl x => decide (x ∈ G.star w)
  | .inr _,.inr _ => false

omit [DecidableEq W] [Fintype W] in
theorem adjacent_iff (G : Graph V W) (x y : V ⊕ W) :
    adjacent G x y = true ↔ G.Adj x y := by
  cases x <;> cases y <;> simp [adjacent,Graph.Adj]

variable [Fintype R] {M : R → V ⊕ W → K}

def coldFind (G : Graph V W) (M : R → V ⊕ W → K) (i : V ⊕ W)
    (vertices : List (V ⊕ W)) (rows : List R) : Option ((V ⊕ W) × R) :=
  (vertices.find? fun x => adjacent G i x && selected M x).bind fun x =>
    (rows.find? fun r => M r x != 0).map (fun r => (x,r))

omit [DecidableEq W] [Fintype W] in
theorem cold_spec (vertices : List (V ⊕ W)) (rows : List R)
    (covers : ∀ x, x ∈ vertices) (full : ∀ r, r ∈ rows)
    (dead : Dead M i) (nz : a i ≠ 0) :
    match coldFind G M i vertices rows with
    | none => ∀ x, G.Adj i x → ¬ Live M x
    | some (x,r) => G.Adj i x ∧ M r x ≠ 0 ∧ minor a (M r) i x ≠ 0 := by
  unfold coldFind
  cases h : vertices.find? (fun x => adjacent G i x && selected M x) with
  | none =>
    intro x adj live
    have hn := List.find?_eq_none.mp h x (covers x)
    have sel : selected M x = true := decide_eq_true live
    exact hn (by simp only [(adjacent_iff ..).mpr adj,sel,Bool.and_self])
  | some x =>
    have test := List.find?_some (p := fun x => adjacent G i x && selected M x) h
    rw [Bool.and_eq_true] at test
    obtain ⟨ha,hs⟩ := test
    simp only [Option.bind_some]
    cases g : rows.find? (fun r => M r x != 0) with
    | none =>
      obtain ⟨r,ne⟩ := (show ∃ r, M r x ≠ 0 from of_decide_eq_true hs)
      have no := List.find?_eq_none.mp g r (full r)
      simp [ne] at no
    | some r =>
      have nr : M r x ≠ 0 := by simpa using
        (List.find?_some (p := fun r => M r x != 0) g)
      exact ⟨(adjacent_iff ..).mp ha,nr,triangular_minor nz nr (dead r)⟩

end UMP.Connect.Tower
