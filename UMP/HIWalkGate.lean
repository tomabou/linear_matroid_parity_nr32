import UMP.HIWalkMerge

/-!
# Where the pivot pair is inserted

Before the splice, every crossing into the region leaves one fixed
vertex. On a simple path that vertex can be used at most once.
-/

namespace UMP.HI.Config
variable {V F : Type} {s : State V F} {p q : List V} {u x : V} {mask : V → Bool}

structure Gate (s : State V F) (mask : V → Bool) (u : V) : Prop where
  out : mask u = false
  root : ∀ z, s.known z = false → mask z = false
  cross : ∀ v w, Link s v w → mask v = false → mask w = true → v = u

theorem Gate.clear (a : Gate s mask u) (chain : (x :: p).IsChain (Link s))
    (away : u ∉ x :: p) (out : mask x = false) : ∀ z ∈ x :: p, mask z = false := by
  induction p generalizing x with
  | nil => simpa using out
  | cons y p ih =>
    obtain ⟨e,tail⟩ := List.isChain_cons_cons.mp chain
    have hy : mask y = false := Bool.eq_false_iff.mpr fun h =>
      away (List.mem_cons.mpr (.inl (a.cross _ _ e out h).symm))
    intro z hz
    rcases List.mem_cons.mp hz with rfl|mem
    · exact out
    exact ih tail (fun h => away (List.mem_cons_of_mem _ h)) hy _ mem

theorem Gate.anchor (a : Gate s mask u) (walk : Track s p u)
    (nd : p.Nodup) : ∀ z ∈ p, mask z = false := by
  obtain ⟨w,b,rfl⟩ := walk
  have away : u ∉ b := fun h =>
    (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
  have pre := w.prefix
  intro z hz
  rcases List.mem_append.mp hz with hz|hz
  · cases b with
    | nil => contradiction
    | cons x l =>
      exact a.clear pre.chain away (a.root _ (pre.root _ _ rfl).2.2) z hz
  · rw [List.mem_singleton.mp hz]
    exact a.out

theorem Gate.tail (a : Gate s mask u) (pre : Track s p u) (walk : Track s (p ++ q) x)
    (nd : (p ++ q).Nodup) (hit : ∃ z ∈ p ++ q, mask z = true) :
    u ∉ q ∧ q.IsChain (Link s) ∧ (∃ b l, q = b :: l ∧ mask b = true) ∧
    (∃ l, q = l ++ [x]) := by
  obtain ⟨simple,_,apart⟩ := List.nodup_append.mp nd
  have clear := a.anchor pre simple
  have mem : u ∈ p := by obtain ⟨b,e⟩ := pre.2; simp [e]
  have miss : u ∉ q := fun h => apart _ mem _ h rfl
  have chain := (List.isChain_append.mp walk.1.chain).2.1
  obtain ⟨z,hz,e⟩ := hit
  have hq := (List.mem_append.mp hz).resolve_left fun h =>
    Bool.noConfusion (e.symm.trans (clear _ h))
  refine ⟨miss,chain,?_,?_⟩
  · cases q with
    | nil => contradiction
    | cons b l =>
      exact ⟨b,l,rfl,Bool.eq_true_of_not_eq_false fun out =>
        Bool.noConfusion (e.symm.trans (a.clear chain miss out _ hq))⟩
  · have last := List.getLast?_eq_some_iff.mpr walk.2
    rw [List.getLast?_append_of_ne_nil _ (List.ne_nil_of_mem hq)] at last
    exact List.getLast?_eq_some_iff.mp last

end UMP.HI.Config
