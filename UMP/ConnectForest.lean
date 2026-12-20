import UMP.ConnectCut

/-!
# Dynamic spanning forest of the cover

The state stores tree records and unused records separately. On a tree
deletion search the unused records in order for a replacement across the
cut. Exactly one replacement suffices. The search here scans a list.
Its cost is separate from the bound on the number of tree exchanges.
-/

namespace UMP.Connect

variable {V : Type} {L U B : List (Edge V)} {e : Edge V}

inductive Forest : List (Edge V) → Prop
  | nil : Forest []
  | join {e : Edge V} {L : List (Edge V)} :
      Forest L → ¬ Reach L e.1 e.2 → Forest (e::L)

structure State (V : Type) where
  tree : List (Edge V)
  spare : List (Edge V)

def State.edges (s : State V) : List (Edge V) := s.tree ++ s.spare

structure Valid (s : State V) : Prop where
  acyclic : Forest s.tree
  spans : ∀ v ∈ s.spare, Reach s.tree v.1 v.2

def empty (V : Type) : State V := ⟨[],[]⟩

theorem empty_valid : Valid (empty V) :=
  ⟨.nil,fun _ h => by contradiction⟩

variable {s : State V}

theorem Valid.reach (h : Valid s) {x y : V} :
    Reach s.edges x y ↔ Reach s.tree x y := by
  constructor
  · intro hr
    apply hr.lift
    intro v hv
    exact (List.mem_append.mp hv).elim Reach.edge (h.spans _)
  · exact fun ht => ht.mono (List.subset_append_left ..)

variable [DecidableEq V]

theorem Forest.erase (h : Forest L) (e : Edge V) : Forest (L.erase e) := by
  induction h with
  | nil => exact .nil
  | @join v M ht hn ih =>
    by_cases he : v = e
    · subst v
      rwa [List.erase_cons_head]
    · rw [List.erase_cons_tail (by simpa using he)]
      exact .join ih (fun h => hn (h.mono List.erase_subset))

/-- Every selected edge is a bridge of the selected graph. -/
theorem Forest.bridge (h : Forest L) (he : e ∈ L) :
    ¬ Reach (L.erase e) e.1 e.2 := by
  induction h with
  | nil => contradiction
  | @join v M ht hn ih =>
    by_cases hv : v = e
    · subst v
      rwa [List.erase_cons_head]
    · rw [List.erase_cons_tail (by simpa using hv)]
      have hm := (List.mem_cons.mp he).resolve_left (Ne.symm hv)
      exact fun hp => hn ((exchange (v := e) hp (ih hm)).mono (List.perm_cons_erase hm).symm.subset)

def add (s : State V) (e : Edge V) : State V :=
  let f := label s.tree
  if f e.1 = f e.2 then ⟨s.tree,e :: s.spare⟩ else ⟨e :: s.tree,s.spare⟩

theorem Valid.add (h : Valid s) (e : Edge V) : Valid (Connect.add s e) := by
  dsimp only [Connect.add]
  split
  next he =>
    refine ⟨h.acyclic,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact reach_iff.mpr he
    · exact h.spans _ hv
  next he =>
    exact ⟨.join h.acyclic (mt reach_iff.mp he),fun _ hv => (h.spans _ hv).keep _⟩

theorem add_edges (s : State V) (e : Edge V) :
    (add s e).edges.Perm (e::s.edges) := by
  dsimp only [add,State.edges]
  split
  · exact List.perm_middle
  · exact List.Perm.refl _

def crossing (U B : List (Edge V)) :=
  let f := label U
  B.find? fun a => decide (f a.1 ≠ f a.2)

def repair (U B : List (Edge V)) : State V :=
  match crossing U B with
  | none => ⟨U,B⟩
  | some a => ⟨a::U,B.erase a⟩

theorem repair_edges (U B : List (Edge V)) :
    (repair U B).edges.Perm (U ++ B) := by
  unfold repair
  cases h : crossing U B with
  | none => exact List.Perm.refl _
  | some a =>
    have ha : a ∈ B := List.mem_of_find?_eq_some h
    exact List.perm_middle.symm.trans ((List.perm_cons_erase ha).symm.append_left U)

theorem repair_valid (hu : Forest U)
    (hs : ∀ v ∈ B, Reach (e::U) v.1 v.2) : Valid (repair U B) := by
  unfold repair
  cases h : crossing U B with
  | none =>
    refine ⟨hu,?_⟩
    intro v hv
    have he := List.find?_eq_none.mp h v hv
    apply reach_iff.mpr
    simpa using he
  | some a =>
    have ha : a ∈ B := List.mem_of_find?_eq_some h
    have hn : ¬ Reach U a.1 a.2 :=
      mt reach_iff.mp (of_decide_eq_true (List.find?_some (p := fun v : Edge V =>
        decide (label U v.1 ≠ label U v.2)) h))
    have hr := exchange (e := e) (v := a) (hs _ ha) hn
    refine ⟨.join hu hn,?_⟩
    intro v hv
    exact (hs _ (List.mem_of_mem_erase hv)).reinsert hr
      (List.subset_cons_of_subset _ (List.Subset.refl _))

/-- A request to remove an absent edge is a no-op. -/
def drop (s : State V) (e : Edge V) : State V :=
  if e ∈ s.tree then repair (s.tree.erase e) s.spare else ⟨s.tree,s.spare.erase e⟩

theorem Valid.drop (h : Valid s) (e : Edge V) : Valid (Connect.drop s e) := by
  unfold Connect.drop
  split
  next he =>
    exact repair_valid (e := e) (h.acyclic.erase e)
      (fun _ hv => (h.spans _ hv).mono (List.perm_cons_erase he).subset)
  next =>
    exact ⟨h.acyclic,fun _ hv => h.spans _ (List.mem_of_mem_erase hv)⟩

theorem drop_edges (s : State V) (e : Edge V) :
    (drop s e).edges.Perm (s.edges.erase e) := by
  unfold drop State.edges
  split
  next he =>
    rw [List.erase_append_left _ he]
    exact repair_edges _ _
  next he =>
    rw [List.erase_append_right _ he]

end UMP.Connect
