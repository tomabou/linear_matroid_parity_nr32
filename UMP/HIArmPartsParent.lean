import UMP.HIArmPartsSeal
import UMP.HIArmCrossPath

/-!
# The actual cut immediately before a pending entry

SO1 bounds every parent in the remaining suffix from below. Equality
for an adjacent vertex would force the vertex to be an upper entry by
SO2, since this cut still separates two distinct blocks. Entry then
forces the very first vertex of the suffix. This argument does not
apply to an already labeled separator inside a contracted block.
-/

namespace UMP.HI.Config
open Finset Reverse

variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {s : State V F} {x y z u v : V} {c : Config V} {b : List V}

structure PendingCut (c : Config V) (s : State V F) (x y : V) (b : List V) : Prop where
  endLab : s.labeled x = true
  pending : Pending s y
  route : s.path x = s.path (s.parent y) ++ y :: b
  before : c.rank s (s.parent y) < c.rank s x
  part : c.ArmPart s (s.parent y)
  confined : c.ArmSeal s (s.parent y)

theorem pending_cut (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    {A : V → V → F} {m : ℕ} (tr : c.Changes c.ChartSource (c.start A) m s)
    (ok : c.ChartSource s) (active : s.Available) (lx : s.labeled x = true)
    (my : y ∈ s.path x) (un : s.labeled y = false) : ∃ b, c.PendingCut s x y b := by
  have p := ok.2.2.1
  have core := ok.1.1.core p ok.1.2.1
  have order := ok.1.2.2
  have known := (p.tracked.table.paths _ _ my).resolve_right (by simp [un])
  have pend : Pending s y := ⟨known,un⟩
  obtain ⟨b,eq⟩ := ok.1.1.entry.path _ lx _ pend my
  have lp : s.labeled (s.parent y) = true := core.ord.pred _ known
  have hit := p.walks.last lp
  have diff := p.split_blocks lx eq un hit List.mem_cons_self
  have listed := (active _ lp).resolve_right (fun only => diff
    (only y (ok.1.1.entry.edge _ pend).symm))
  have nr := (State.LiveSlots.trace bank ne tr).1 _ listed
  refine ⟨b,lx,pend,eq,?_,ArmParts.trace bank ne tr _ lp nr,ArmSeals.trace bank ne tr _ lp nr⟩
  have lo := (order.path core p ok.2.2.2 lx my).trans (order.label x lx)
  rw [floorRank,p.tracked.names.waiting _ un] at lo
  refine lt_of_le_of_ne lo fun ranks => ?_
  have same : s.parent y = x := core.ord.unique _ _ lp lx ranks
  rw [same] at eq
  have len := congrArg List.length eq
  simp at len

theorem PendingCut.after (h : c.PendingCut s x y b) (ok : c.ChartSource s)
    (mv : v ∈ y :: b) :
    s.known v = true ∧ c.rank s (s.parent y) ≤ c.rank s (s.parent v) ∧
      s.block (s.parent y) ≠ s.block v := by
  obtain ⟨p,o⟩ := ok.2.2
  have core := ok.1.1.core p ok.1.2.1
  have order := ok.1.2.2
  have lp : s.labeled (s.parent y) = true := core.ord.pred _ h.pending.1
  have ch := (p.walks.path _ h.endLab).chain
  have nd := p.simple _ h.endLab
  obtain ⟨pre,last⟩ := p.walks.ends _ lp
  rw [h.route,last,List.append_assoc,List.singleton_append] at ch nd
  have tail := (List.isChain_append.mp ch).2.1
  have known := o.tail core tail (List.nodup_append.mp nd).2.1 v mv
  have separate : ∀ w ∈ y :: b, s.block (s.parent y) ≠ s.block w :=
    fun _ m => p.split_blocks h.endLab h.route h.pending.2 (p.walks.last lp) m
  have lo := arm_bound (fun _ _ => order.link o core.ord.pred) tail mv separate
  exact ⟨known,lo.trans (order.parent _),separate _ mv⟩

theorem PendingCut.first (h : c.PendingCut s x y b) (ok : c.ChartSource s)
    (mv : v ∈ y :: b) (un : s.labeled v = false) (eq : s.parent v = s.parent y) : v = y := by
  obtain ⟨a,e⟩ := ok.1.1.entry.path _ h.endLab _ ⟨(h.after ok mv).1,un⟩
    (by rw [h.route]; exact List.mem_append_right _ mv)
  rw [h.route,eq,List.append_cancel_left_eq,List.cons.injEq] at e
  exact e.1.symm

theorem PendingCut.strict (h : c.PendingCut s x y b) (ok : c.ChartSource s)
    (mv : v ∈ b) (un : s.labeled v = false) : c.rank s (s.parent y) < c.rank s (s.parent v) := by
  have m := List.mem_cons_of_mem y mv
  obtain ⟨known,le,_⟩ := h.after ok m
  have p := ok.2.2.1
  have core := ok.1.1.core p ok.1.2.1
  refine lt_of_le_of_ne le fun ranks => ?_
  have eq := core.ord.unique _ _ (core.ord.pred _ known) (core.ord.pred _ h.pending.1) ranks.symm
  have nd := p.simple _ h.endLab
  rw [h.route] at nd
  exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 ((h.first ok m un eq) ▸ mv)

theorem PendingCut.contact (h : c.PendingCut s x y b) (ok : c.ChartSource s)
    (mu : u ∈ s.frag (s.parent y)) (mv : v ∈ y :: b) (adj : Adj s.A u v) :
    u = s.parent y ∧ v = y := by
  have p := ok.2.2.1
  have core := ok.1.1.core p ok.1.2.1
  obtain ⟨known,lo,diff⟩ := h.after ok mv
  have lp := core.ord.pred _ h.pending.1
  have lu := (h.part.member mu).1
  have hi : c.rank s u ≤ c.rank s (s.parent y) := le_of_not_gt fun later =>
    diff (h.part.block p ok.2.2.2 lp (h.confined.no_exit mu later adj)).symm
  have mid : c.rank s (s.parent v) ≤ c.rank s u := core.ord.so1 _ _ known lu adj.symm
  have eq : u = s.parent y := core.ord.unique _ _ lu lp (le_antisymm hi (lo.trans mid))
  have par : s.parent v = s.parent y :=
    core.ord.unique _ _ (core.ord.pred _ known) lp (le_antisymm (mid.trans hi) lo)
  have sep : s.block v ≠ s.block (s.parent v) := by rw [par]; exact diff.symm
  have up := core.boundary.so2 _ known sep (by rw [par,← eq]; exact adj.symm)
  exact ⟨eq,h.first ok mv (Bool.eq_false_iff.mpr (core.boundary.entry _ known up sep)) par⟩

theorem PendingCut.later (h : c.PendingCut s x y b) (ok : c.ChartSource s) :
    Reverse.Later c s (s.parent y) b.toFinset := by
  intro v mv
  have m := List.mem_toFinset.mp mv
  have tail := List.mem_cons_of_mem y m
  obtain ⟨known,lo,_⟩ := h.after ok tail
  refine ⟨known,lo,fun _ e => ?_⟩
  have same := (h.contact ok h.part.endpoint tail e).2
  have nd := ok.2.2.1.simple _ h.endLab
  rw [h.route] at nd
  exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (same ▸ m)

theorem PendingCut.prepend (h : c.PendingCut s x y b) (ok : c.ChartSource s)
    (odd : Odd (s.frag (s.parent y)).toFinset.card)
    (rigid : Rigid s ((s.frag (s.parent y)).toFinset.erase (s.parent y))) :
    PrependPiece c s (s.parent y) y x b.toFinset := by
  have nd := ok.2.2.1.simple _ h.endLab
  rw [h.route] at nd
  obtain ⟨_,tail,apart⟩ := List.nodup_append.mp nd
  refine ⟨⟨h.part.endpoint,fun _ m => (h.part.member m).1,?_,odd,rigid⟩,
    h.before,?_,?_,h.pending.1,rfl,h.later ok⟩
  · intro u m
    exact or_iff_not_imp_left.mpr fun later _ e => h.confined.no_exit m (lt_of_not_ge later) e
  · rw [← List.toFinset_cons]
    exact disjoint_left.mpr fun _ m n =>
      apart _ (h.part.on_path (List.mem_toFinset.mp m)) _ (List.mem_toFinset.mp n) rfl
  · exact fun m => (List.nodup_cons.mp tail).1 (List.mem_toFinset.mp m)

theorem PendingCut.open_tail (h : c.PendingCut s x y b) (ok : c.ChartSource s)
    (wire : Wired s) : OpenRoute s.A b x := by
  have lp := (ok.1.1.core ok.2.2.1 ok.1.2.1).ord.pred _ h.pending.1
  have path := wire _ h.endLab
  rw [h.route] at path
  exact (path.split (wire _ lp)).2

theorem PendingCut.odd_tail (h : c.PendingCut s x y b) (ok : c.ChartSource s)
    (wire : Wired s) : Odd b.toFinset.card := by
  have nd := ok.2.2.1.simple _ h.endLab
  rw [h.route] at nd
  have simple := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2
  rw [List.toFinset_card_of_nodup simple]
  obtain ⟨p,eq,hp⟩ := h.open_tail ok wire
  have even {q : List V} (paired : Coupled s.A q) : ∃ a, q.length = 2*a := by
    induction paired with
    | nil => exact ⟨0,rfl⟩
    | cons _ _ ih =>
      obtain ⟨i,e⟩ := ih
      exact ⟨i+1,by simp [e,Nat.mul_add]⟩
  obtain ⟨r,e⟩ := even hp
  exact ⟨r,by simp [eq,e]⟩

theorem PendingCut.terminal (h : c.PendingCut s x y b) (ok : c.ChartSource s)
    (part : c.ArmPart s x) : s.frag x <:+ b ∧ Reverse.Later c s (s.parent y) (s.frag x).toFinset := by
  have first : y :: b <:+ s.path x := ⟨_,h.route.symm⟩
  have sub := (List.suffix_or_suffix_of_suffix part.suffix first).resolve_right fun q =>
    Bool.noConfusion (h.pending.2.symm.trans (part.member (q.mem List.mem_cons_self)).1)
  obtain ⟨a,e⟩ := sub
  have tail : s.frag x <:+ b := by
    cases a with
    | nil =>
      simp at e
      have m : y ∈ s.frag x := by simp [e]
      exact Bool.noConfusion (h.pending.2.symm.trans (part.member m).1)
    | cons z a => exact ⟨a,(List.cons.inj e).2⟩
  exact ⟨tail,fun _ m => h.later ok _ (List.mem_toFinset.mpr (tail.mem (List.mem_toFinset.mp m)))⟩


theorem ArmPart.three (h : c.ArmPart s x) (ok : c.ChartSource s) (lx : s.labeled x = true)
    (nr : s.retired x = false) (eq : s.frag x = [u,v,x]) : InnerPiece s x := by
  have nd := (ok.2.2.1.simple x lx).sublist h.suffix.sublist
  rw [eq] at nd
  simp at nd
  have uv : u ≠ v := nd.1.1
  have ux : u ≠ x := nd.1.2
  have vx : v ≠ x := nd.2
  refine ⟨lx,nr,?_,?_⟩
  · rw [eq,List.toFinset_card_of_nodup (by simp [uv,ux,vx])]
    exact ⟨1,rfl⟩
  · have dis : Disjoint ({u} : Finset V) {v} := by simp [uv]
    have pair : Rigid s (({u} : Finset V) ∪ {v}) := by
      refine Rigid.link ok.1.1.bi dis (mem_singleton_self u) (mem_singleton_self v)
        (by simp) (fun _ m _ n _ => ⟨mem_singleton.mp m,mem_singleton.mp n⟩) ?_ ?_ <;>
        simpa using Rigid.empty s
    have e : (s.frag x).toFinset.erase x = ({u} : Finset V) ∪ {v} := by
      rw [eq]
      ext w
      by_cases a : w = x
      · simp [a,Ne.symm ux,Ne.symm vx]
      · simp [a]
    rw [e]
    exact pair

theorem ArmSeal.exception_inner (h : c.ArmSeal s x) (a : c.ArmPart s x)
    (ok : c.ChartSource s) (lx : s.labeled x = true) (nr : s.retired x = false)
    (m : y ∈ s.frag x) (lt : c.rank s x < c.rank s y) : InnerPiece s x := by
  obtain ⟨_,eq,_⟩ := h y m lt
  exact a.three ok lx nr eq

theorem PendingCut.split_terminal (h : c.PendingCut s x y (s.frag x))
    (ok : c.ChartSource s) (wire : Wired s) (lx : s.retired x = false)
    (prior : InnerPiece s (s.parent y))
    (inner : Rigid s ((s.frag x).toFinset.erase x)) :
    SplitArm c s (s.parent y) x (s.frag (s.parent y) ++ y :: s.frag x) :=
  .cons prior h.pending.1 rfl h.before (h.later ok)
    (.last ⟨h.endLab,lx,h.odd_tail ok wire,inner⟩)


/-- A pending separator needs no separate order hypotheses in SplitArm.
It suffices to supply the next piece and the decomposition after the cut. -/
theorem PendingCut.split (h : c.PendingCut s x y b) (ok : c.ChartSource s)
    (parts : c.ArmParts s) (prior : InnerPiece s (s.parent y)) (tail : SplitArm c s z x b) :
    SplitArm c s (s.parent y) x (s.frag (s.parent y) ++ y :: b) := by
  obtain ⟨p,o⟩ := ok.2.2
  have core := ok.1.1.core p ok.1.2.1
  have order := ok.1.2.2
  have piece : InnerPiece s z ∧ s.frag z ⊆ b := by
    cases tail with
    | last a => exact ⟨a,List.Subset.refl _⟩
    | cons a _ _ _ _ _ => exact ⟨a,fun _ m => List.mem_append_left _ m⟩
  obtain ⟨piece,sub⟩ := piece
  have mz : z ∈ y :: b :=
    List.mem_cons_of_mem _ (sub (parts _ piece.labeled piece.live).endpoint)
  have chain := (p.walks.path _ h.endLab).chain
  obtain ⟨a,last⟩ := p.walks.ends _ prior.labeled
  rw [h.route,last,List.append_assoc,List.singleton_append] at chain
  have lo := arm_bound (fun _ _ => order.link o core.ord.pred)
    (List.isChain_append.mp chain).2.1 mz (fun _ m => (h.after ok m).2.2)
  have lt : c.rank s (s.parent y) < c.rank s z := by
    apply lt_of_le_of_ne (lo.trans (order.label _ piece.labeled))
    intro e
    have eq := core.ord.unique _ _ prior.labeled piece.labeled e
    exact (h.after ok mz).2.2 (congrArg s.block eq)
  exact .cons prior h.pending.1 rfl lt
    (fun _ m => h.later ok _ (List.mem_toFinset.mpr (sub (List.mem_toFinset.mp m)))) tail

end UMP.HI.Config
