import UMP.HILabelState

/-!
# Comparing ranks via block entries

Only two local comparisons per vertex are used. On crossing a block
boundary, the old vertex is the parent of the new block name. Thus the
rank of the parent of the block name never decreases along a walk.
-/

namespace UMP.HI.Config
variable {V F : Type} {c : Config V} {s : State V F} {x y z : V} {f : Fork V}

def floorRank (c : Config V) (s : State V F) (x : V) := c.rank s (s.parent (s.block x))

structure BlockOrder (c : Config V) (s : State V F) : Prop where
  fixed : ∀ z, s.block (s.block z) = s.block z
  parent : ∀ x, c.floorRank s x ≤ c.rank s (s.parent x)
  label : ∀ x, s.labeled x = true → c.floorRank s x ≤ c.rank s x

theorem BlockOrder.start [DecidableEq V] (c : Config V) (A : V → V → F) :
    c.BlockOrder (c.start A) := ⟨fun _ => rfl,fun _ => le_rfl,fun _ _ => le_rfl⟩

theorem BlockOrder.link (a : c.BlockOrder s) (old : Origins s)
    (pred : ∀ v, s.known v = true → s.labeled (s.parent v) = true)
    (e : Link s x y) : c.floorRank s x ≤ c.floorRank s y := by
  rcases e with eq|⟨name,par⟩
  · simp only [floorRank,eq,le_refl]
  cases h : s.known y with
  | false => rw [← par,old.root y h]
  | true =>
    have l := pred y h
    rw [par] at l
    change c.floorRank s x ≤ c.rank s (s.parent (s.block y))
    rw [name,par]
    exact a.label x l

theorem tail_bound {p : List V} (val : V → ℕ)
    (mono : ∀ u v, Link s u v → val u ≤ val v)
    (chain : (p ++ [x]).IsChain (Link s)) (m : z ∈ p ++ [x]) : val z ≤ val x := by
  induction p generalizing z with
  | nil => rw [List.mem_singleton.mp m]
  | cons b p ih =>
    rw [List.cons_append] at chain m
    have tail := fun w => ih (z := w) chain.tail
    rcases List.mem_cons.mp m with rfl|mem
    · cases p with
      | nil => exact mono _ _ (List.isChain_cons_cons.mp chain).1
      | cons v vs =>
        exact (mono _ _ (List.isChain_cons_cons.mp chain).1).trans (tail v List.mem_cons_self)
    · exact tail _ mem

theorem arm_bound {p : List V} (mono : ∀ u v, Link s u v → c.floorRank s u ≤ c.floorRank s v)
    (chain : (x :: p).IsChain (Link s)) (m : z ∈ p)
    (away : ∀ v ∈ p, s.block x ≠ s.block v) : c.rank s x ≤ c.floorRank s z := by
  cases p with
  | nil => contradiction
  | cons u p =>
    obtain ⟨link,tail⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨name,par⟩ := link.resolve_left (away _ List.mem_cons_self)
    have first : c.rank s x = c.floorRank s u := by rw [floorRank,name,par]
    rw [first]
    clear away chain link name par first
    induction p generalizing u with
    | nil => rw [List.mem_singleton.mp m]
    | cons v p ih =>
      rcases List.mem_cons.mp m with rfl|h
      · exact le_rfl
      · exact (mono _ _ (List.isChain_cons_cons.mp tail).1).trans (ih v h tail.tail)

variable [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]

theorem BlockOrder.path (a : c.BlockOrder s) (core : c.Core s) (p : Forest s) (old : Origins s)
    (lx : s.labeled x = true) (m : z ∈ s.path x) : c.floorRank s z ≤ c.floorRank s x := by
  have walk := (p.walks.path x lx).chain
  obtain ⟨b,h⟩ := p.walks.ends x lx
  rw [h] at walk m
  exact tail_bound _ (fun _ _ => a.link old core.ord.pred) walk m

theorem BlockOrder.joint (a : c.BlockOrder s) (core : c.Core s) (p : Forest s) (old : Origins s)
    (lx : s.labeled x = true) (ly : s.labeled y = true) (found : s.fork x y = some f)
    (eq : f.left = f.right) (ins : f.inside s z = true) :
    c.rank s f.left ≤ c.floorRank s z := by
  obtain ⟨v,hv,e⟩ := List.any_eq_true.mp ins
  rw [Fork.seeds,ite_eq_left eq] at hv
  have same : c.floorRank s z = c.floorRank s v := by rw [floorRank,floorRank,beq_iff_eq.mp e]
  rw [same]
  obtain ⟨hi,lo⟩ := p.walks.arms p.simple lx ly found
  rw [← eq] at lo
  have ne (w : V) (h : w ∈ f.arms) : s.block f.left ≠ s.block w :=
    fun b => fork_misses found (p.simple _ lx) (p.simple _ ly) b.symm h
  have mono := fun u v => a.link (x := u) (y := v) old core.ord.pred
  rcases List.mem_append.mp hv with m|m
  · exact arm_bound mono hi m fun w h => ne w (List.mem_append_left _ h)
  · exact arm_bound mono lo m fun w h => ne w (List.mem_append_right _ h)

theorem BlockOrder.arrival (a : c.BlockOrder s) (core : c.Core s) (p : Forest s)
    (old : Origins s) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (found : s.fork x y = some f) (m : arrivals s f z) :
    c.rank s (s.parent z) ≤ c.rank s (s.parent x) ∨ c.rank s (s.parent z) ≤ c.rank s y := by
  have e : c.rank s (s.parent z) = c.floorRank s z := by rw [floorRank,p.tracked.names.waiting z m.2]
  rw [e]
  obtain ⟨_,_,_,hi,lo⟩ := s.fork_spec found
  rcases List.mem_append.mp m.1 with h|h
  · rw [hi] at h
    exact .inl ((a.path core p old lx (tail_sub h)).trans (a.parent x))
  · rw [lo] at h
    exact .inr ((a.path core p old ly (tail_sub h)).trans (a.label y ly))

theorem Entry.strict (a : Entry s) (core : c.Core s) (p : Forest s) (old : Origins s)
    (lx : s.labeled x = true) (ly : s.labeled y = true) (found : s.fork x y = some f)
    (sep : s.block x ≠ s.block y) (lt : c.height s y < c.height s x)
    (eq : f.left = f.right) : x ≠ f.left := by
  intro atLeft
  obtain ⟨_,_,⟨q,t,path,_⟩,_,lo⟩ := s.fork_spec found
  have inside : f.inside s y = true := by
    apply f.contains
    apply List.mem_append_right
    rw [lo]
    exact (p.walks.lastSide ly (by rw [path]; simp)).resolve_right
      (fun h => sep (congrArg s.block (atLeft.trans (eq.trans h.symm))))
  have hit : (s.path y).any (f.inside s) = true := List.any_eq_true.mpr
    ⟨y,by obtain ⟨u,m⟩ := p.walks.ends _ ly; simp [m],inside⟩
  have meet := a.cross p old lx ly found eq (old.known core p lx ly found) ly hit
  have mass := core.mass y ly
  change Path.mass c.real (s.path y) = 2 * c.height s y at mass
  have left := core.mass x lx
  change Path.mass c.real (s.path x) = 2 * c.height s x at left
  rw [← atLeft] at meet
  have sum := congrArg (Path.mass c.real) meet
  rw [Path.mass_append] at sum
  change c.height s y < c.height s x at lt
  omega

end UMP.HI.Config
