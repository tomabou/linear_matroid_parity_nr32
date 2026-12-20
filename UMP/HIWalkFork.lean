import UMP.HIWalk

/-!
# Both strict-arm properties from the actual block parents
-/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] {s : State V F} {x y : V} {f : Fork V}

theorem Walks.arms (a : Walks s) (p : SimplePaths s)
    (lx : s.labeled x = true) (ly : s.labeled y = true) (found : s.fork x y = some f) :
    (f.left :: f.high).IsChain (Link s) ∧ (f.right :: f.low).IsChain (Link s) := by
  obtain ⟨_,⟨b,h,e,_⟩,⟨c,l,d,_⟩,hi,lo⟩ := s.fork_spec found
  have px := p _ lx
  have py := p _ ly
  have u := (a.path _ lx).chain
  have v := (a.path _ ly).chain
  rw [e] at px hi u
  rw [d] at py lo v
  rw [hi,lo,suffix_of_simple px,suffix_of_simple py]
  exact ⟨(List.isChain_split.mp u).2,(List.isChain_split.mp v).2⟩

theorem Walks.entry (a : Walks s) (p : SimplePaths s) (dormant : Dormant s)
    (names : BudNames s) (found : s.fork x y = some f) : ArmEntry s f := by
  obtain ⟨eq,⟨b,h,e,_⟩,⟨c,l,d,_⟩,_⟩ := s.fork_spec found
  have lx : s.labeled x = true := by
    apply Bool.eq_true_of_not_eq_false
    intro u
    rw [dormant x u] at e
    simp at e
  have ly : s.labeled y = true := by
    apply Bool.eq_true_of_not_eq_false
    intro u
    rw [dormant y u] at d
    simp at d
  obtain ⟨high,low⟩ := a.arms p lx ly found
  rintro z hz ⟨w,hw,same⟩
  have ne : s.block f.left ≠ s.block w :=
    fun e => fork_misses found (p _ lx) (p _ ly) e.symm hw
  rw [← names.waiting _ hz.2,same]
  rcases List.mem_append.mp hw with h|h
  · exact List.mem_append_left _ (enter high h ne).1
  · exact List.mem_append_right _ (enter low h (eq ▸ ne)).1

theorem Walks.apart (a : Walks s) (p : SimplePaths s)
    (lx : s.labeled x = true) (ly : s.labeled y = true) (found : s.fork x y = some f) :
    ∀ v ∈ f.low, v ∉ s.path x := by
  have low := (a.arms p lx ly found).2
  obtain ⟨eq,⟨b,h,e,_⟩,⟨c,l,d,_⟩,hi,lo⟩ := s.fork_spec found
  have px := p _ lx
  have py := p _ ly
  have walk := a.path _ lx
  have disj := high_apart found px
  rw [e] at px hi walk
  rw [d] at py lo disj
  rw [suffix_of_simple px] at hi
  rw [suffix_of_simple py] at lo
  intro v hv mem
  have ne : s.block v ≠ s.block f.left :=
    fun ex => fork_misses found (p _ lx) (p _ ly) ex (List.mem_append_right _ hv)
  rw [e] at mem
  rcases List.mem_append.mp mem with prev|after
  · obtain ⟨i,j,rfl⟩ := List.append_of_mem prev
    rw [List.append_assoc,List.cons_append] at walk px
    have miss := walk.noReturn px (List.mem_append_right j List.mem_cons_self) ne
    rw [eq] at miss
    rw [show i ++ v :: (j ++ f.left :: h) = (i ++ [v]) ++ (j ++ f.left :: h) by simp] at walk
    have prior := walk.prefix
    exact prior.misses low miss v hv (prior.closed (List.mem_append_right _ List.mem_cons_self)).1
  · rcases List.mem_cons.mp after with rfl|after
    · exact ne rfl
    rw [← hi] at after
    rw [lo] at hv
    exact disj v after (List.mem_append_right _ (List.mem_cons_of_mem _ hv))

end UMP.HI.Config
