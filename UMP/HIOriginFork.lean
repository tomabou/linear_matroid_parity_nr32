import UMP.HIOrigins

/-!
# Facts at a fork obtained without a Route certificate
-/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F] [Fintype V]
  {s : State V F} {c : Config V} {x y : V} {f : Fork V}

theorem Origins.tail (a : Origins s) (core : c.Core s) {p : List V}
    (walk : (x :: p).IsChain (Link s)) (nd : (x :: p).Nodup) :
    ∀ z ∈ p, s.known z = true := by
  induction p generalizing x with
  | nil => simp
  | cons y p ih =>
    obtain ⟨e,rest⟩ := List.isChain_cons_cons.mp walk
    obtain ⟨miss,simple⟩ := List.nodup_cons.mp nd
    intro z hz
    rcases List.mem_cons.mp hz with rfl|mem
    · apply Bool.eq_true_of_not_eq_false
      intro h
      apply miss
      apply List.mem_cons.mpr
      left
      rcases e with eq|⟨_,prev⟩
      · exact core.single _ h _ eq
      · exact prev.symm.trans (a.root _ h)
    · exact ih rest simple _ mem

theorem Origins.known (a : Origins s) (core : c.Core s) (p : Forest s)
    (lx : s.labeled x = true) (ly : s.labeled y = true) (found : s.fork x y = some f) :
    ∀ z, f.inside s z = true → s.known z = true := by
  obtain ⟨eq,_,_,hi,lo⟩ := s.fork_spec found
  obtain ⟨high,low⟩ := p.walks.arms p.simple lx ly found
  have hs : (f.left :: f.high).Nodup := by rw [hi]; exact suffix_nd (p.simple _ lx) _
  have ls : (f.right :: f.low).Nodup := by rw [lo]; exact suffix_nd (p.simple _ ly) _
  have arm (w : V) (hw : w ∈ f.arms) : s.known w = true :=
    (List.mem_append.mp hw).elim (a.tail core high hs w) (a.tail core low ls w)
  intro z inside
  obtain ⟨w,hw,e⟩ := List.any_eq_true.mp inside
  apply Bool.eq_true_of_not_eq_false
  intro un
  have eqw := core.single z un w (beq_iff_eq.mp e).symm
  subst w
  apply Bool.noConfusion (un.symm.trans (show s.known z = true from ?_))
  unfold Fork.seeds at hw
  split at hw
  · exact arm _ hw
  · next diff =>
    rcases List.mem_cons.mp hw with ez|mem
    · subst z
      exact (diff (core.single _ un _ eq.symm).symm).elim
    · exact arm _ mem

omit [Field F] [DecidableEq F] [Fintype V] in
theorem Walks.lastSide (a : Walks s) (l : s.labeled x = true) (hy : y ∈ s.path x) :
    x ∈ suffix (s.path x) y ∨ x = y := by
  obtain ⟨q,e⟩ := a.ends x l
  rw [e] at hy ⊢
  clear e
  induction q with
  | nil => exact .inr (List.mem_singleton.mp hy).symm
  | cons z q ih =>
    by_cases eq : z = y
    · simp [suffix,eq]
    · have mem : y ∈ q ++ [x] := (List.mem_cons.mp hy).resolve_left (Ne.symm eq)
      simpa [suffix,eq] using ih mem

omit [DecidableEq F] [Fintype V] in
theorem Origins.firstEdge (a : Origins s) (p : Forest s)
    (lx : s.labeled x = true) (ly : s.labeled y = true)
    (found : s.fork x y = some f) (r : c.Route s x y f)
    (g : V) (first : f.high.head? = some g) : Adj s.A f.left g := by
  have h := (p.walks.arms p.simple lx ly found).1
  have mem : g ∈ f.arms := List.mem_append_left _ (List.mem_of_mem_head? first)
  have ne : s.block g ≠ s.block f.left :=
    fun eq => fork_misses found (p.simple _ lx) (p.simple _ ly) eq mem
  have link : Link s f.left g := by
    cases e : f.high with
    | nil => simp [e] at first
    | cons z l =>
      rw [e] at h first
      cases first
      exact (List.isChain_cons_cons.mp h).1
  obtain ⟨name,parent⟩ := link.resolve_left (Ne.symm ne)
  have un := a.name _ (r.known _ (f.contains s mem)) name
  have edge := (r.tree g ⟨mem,un⟩).symm
  rwa [parent] at edge

end UMP.HI.Config
