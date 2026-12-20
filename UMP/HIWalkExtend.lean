import UMP.HIWalkFork

/-!
# Extending and transporting rooted walks
-/

namespace UMP.HI.Config
variable {V F : Type} {s t : State V F} {p q : List V} {x y z : V}

def Track (s : State V F) (p : List V) (x : V) :=
  Walk s p ∧ ∃ a, p = a ++ [x]

theorem Walks.track (a : Walks s) (lx : s.labeled x = true) :
    Track s (s.path x) x := ⟨a.path _ lx,a.ends _ lx⟩

theorem walks_of_track (h : ∀ x, s.labeled x = true → Track s (s.path x) x) :
    Walks s := ⟨fun x l => (h x l).1,fun x l => (h x l).2⟩

theorem Track.move (a : Track s p x)
    (root : ∀ z ∈ p, s.known z = false → t.block z = s.block z ∧
      t.parent z = s.parent z ∧ t.known z = false)
    (step : ∀ u ∈ p, ∀ v ∈ p, Link s u v → Link t u v) : Track t p x := by
  refine ⟨⟨a.1.chain.imp_of_mem_imp (fun u v hu hv => step u hu v hv),?_⟩,a.2⟩
  rintro z l rfl
  obtain ⟨b,d,h⟩ := a.1.root _ _ rfl
  obtain ⟨e,f,g⟩ := root z List.mem_cons_self h
  exact ⟨e.trans b,f.trans d,g⟩

theorem Track.keep (a : Track s p x)
    (eq : ∀ z ∈ p, t.block z = s.block z ∧ t.parent z = s.parent z ∧ t.known z = s.known z) :
    Track t p x := by
  apply a.move
  · intro z hz h
    exact ⟨(eq z hz).1,(eq z hz).2.1,(eq z hz).2.2.trans h⟩
  · intro u hu v hv
    simp only [Link,(eq u hu).1,(eq v hv).1,(eq v hv).2.1,imp_self]

theorem Track.extend (a : Track s p x) (tail : (x :: q).IsChain (Link s))
    (last : ∃ l, x :: q = l ++ [z]) : Track s (p ++ q) z := by
  obtain ⟨w,b,rfl⟩ := a
  rw [List.append_assoc,List.singleton_append]
  refine ⟨⟨List.isChain_split.mpr ⟨w.chain,tail⟩,?_⟩,?_⟩
  · cases b with
    | nil =>
      rintro _ _ h
      cases h
      exact w.root _ _ rfl
    | cons u b =>
      rintro _ _ h
      cases h
      exact w.root _ _ rfl
  · obtain ⟨l,h⟩ := last
    exact ⟨b ++ l,by rw [h,List.append_assoc]⟩

theorem Track.pair (a : Track s p x) (e : Link s x y) (h : Link s y z) :
    Track s (p ++ [y,z]) z :=
  a.extend (List.isChain_cons_cons.mpr ⟨e,List.isChain_pair.mpr h⟩) ⟨[x,y],rfl⟩

theorem same_chain (h : ∀ v ∈ p, s.block v = z) : p.IsChain (Link s) := by
  induction p with
  | nil => exact .nil
  | cons x p ih =>
    have tail := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    cases p with
    | nil => exact .singleton _
    | cons y l =>
      exact List.isChain_cons_cons.mpr ⟨.inl ((h x List.mem_cons_self).trans
        (h y (List.mem_cons_of_mem _ List.mem_cons_self)).symm),tail⟩

theorem Track.upper [DecidableEq V] (a : Track s p x) (h : s.block x = s.block z)
    (all : ∀ u ∈ suffix q z, s.block u = s.block z) :
    Track s (Path.upper p q z) z := by
  have eq : Path.upper p q z = p ++ ((suffix q z).reverse ++ [z]) := by
    simp [Path.upper,Path.turn,suffix,List.append_assoc]
  rw [eq]
  apply a.extend
  · apply same_chain (z := s.block z)
    intro v hv
    simp at hv
    rcases hv with rfl|mem|rfl
    · exact h
    · exact all _ mem
    · rfl
  · exact ⟨x :: (suffix q z).reverse,rfl⟩

end UMP.HI.Config
