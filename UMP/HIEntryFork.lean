import UMP.HIEntryInsert

/-! # Prefix equality at the joint and exact arrival decompositions -/

namespace UMP.HI.Config
variable {V F : Type} {s : State V F} {x y u z : V} {f : Fork V} {p q : List V}
  {mask : V → Bool}

theorem first_cross (chain : (x :: p).IsChain (Link s)) (out : mask x = false)
    (hit : (x :: p).any mask = true) :
    ∃ v w, w ∈ x :: p ∧ mask v = false ∧ mask w = true ∧ Link s v w := by
  induction p generalizing x with
  | nil => simp [out] at hit
  | cons y p ih =>
    obtain ⟨e,c⟩ := List.isChain_cons_cons.mp chain
    cases hy : mask y with
    | true => exact ⟨x,y,by simp,out,hy,e⟩
    | false =>
      have h : (y :: p).any mask = true := by simpa [out] using hit
      obtain ⟨v,w,mem,res⟩ := ih c hy h
      exact ⟨v,w,List.mem_cons_of_mem _ mem,res⟩

theorem prefix_before {x' y' : List V} (eq : p ++ z :: q = x' ++ y') (miss : z ∉ x') :
    ∃ t, p = x' ++ t := by
  rcases List.append_eq_append_iff.mp eq with ⟨a,e,h⟩|⟨b,e,_⟩
  · cases a with
    | nil => exact ⟨[],by simp [e]⟩
    | cons v a =>
      have b := (List.cons.inj h).1
      exact (miss (e.symm ▸ List.mem_append_right _ (List.mem_cons.mpr (.inl b)))).elim
  · exact ⟨b,e⟩

variable [DecidableEq V] [Field F] {c : Config V}

theorem Entry.cross (a : Entry s) (forest : Forest s) (orig : Origins s)
    (lx : s.labeled x = true) (ly : s.labeled y = true)
    (found : s.fork x y = some f) (same : f.left = f.right)
    (known : ∀ z, f.inside s z = true → s.known z = true)
    (lz : s.labeled z = true) (hit : (s.path z).any (f.inside s) = true) :
    s.path z = s.path f.left ++ suffix (s.path z) f.left := by
  have gate := forest.gate lx ly found same known
  have walk := forest.walks.path _ lz
  have entry : ∃ v w, w ∈ s.path z ∧ f.inside s v = false ∧ f.inside s w = true ∧ Link s v w := by
    cases e : s.path z with
    | nil => simp [e] at hit
    | cons b p =>
      rw [e] at walk hit
      exact first_cross walk.chain (gate.root _ (walk.root _ _ rfl).2.2) hit
  obtain ⟨v,w,mem,out,inside,link⟩ := entry
  have idv := gate.cross v w link out inside
  have ne : s.block v ≠ s.block w :=
    fun e => Bool.noConfusion (out.symm.trans ((f.whole s e).trans inside))
  obtain ⟨name,par⟩ := link.resolve_left ne
  have kw := known w inside
  obtain ⟨tail,h⟩ := a.path _ lz w ⟨kw,orig.name w kw name⟩ mem
  rw [par,idv] at h
  have left := forest.tracked.exits.last found
  obtain ⟨pre,e⟩ := forest.walks.ends _ left
  have nd := forest.simple _ lz
  rw [e,List.append_assoc,List.singleton_append] at h
  rw [h] at nd
  rw [h,e,suffix_of_simple nd,List.append_assoc,List.singleton_append]

theorem Entry.decompose (a : Entry s) (forest : Forest s) (orig : Origins s)
    (lx : s.labeled x = true) (ly : s.labeled y = true)
    (found : s.fork x y = some f) (known : ∀ z, f.inside s z = true → s.known z = true)
    (arr : arrivals s f z) :
    ∃ b, s.path (chosen f x y z) = s.path (s.parent z) ++ z :: b ∧
      z ∉ s.path (s.parent z) ∧ (f.left = f.right →
        ∃ tail, s.path (s.parent z) = s.path f.left ++ tail) := by
  have inside := f.contains s arr.1
  have l : s.labeled (chosen f x y z) = true := by unfold chosen; split <;> assumption
  have mem : z ∈ s.path (chosen f x y z) := by
    obtain ⟨_,_,_,hi,lo⟩ := s.fork_spec found
    unfold chosen
    split
    · next hz => rw [hi] at hz; exact tail_sub hz
    · next hz =>
      have m := (List.mem_append.mp arr.1).resolve_left hz
      rw [lo] at m
      exact tail_sub m
  obtain ⟨b,h⟩ := a.path _ l z ⟨known _ inside,arr.2⟩ mem
  have nd := forest.simple _ l
  rw [h] at nd
  refine ⟨b,h,fun m => (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl,?_⟩
  intro same
  have meet := a.cross forest orig lx ly found same known l (List.any_eq_true.mpr ⟨z,mem,inside⟩)
  apply prefix_before (h.symm.trans meet)
  have gate := forest.gate lx ly found same known
  have left := forest.tracked.exits.last found
  exact fun m => Bool.noConfusion
    ((gate.anchor (forest.walks.track left) (forest.simple _ left) z m).symm.trans inside)

end UMP.HI.Config
