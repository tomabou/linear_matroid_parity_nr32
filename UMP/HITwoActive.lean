import UMP.HIRecordedContacts
import UMP.HIPivotSparse

/-! # Each pivot pays with an unlabelled slot on the bud side

The two entrances lose their pending status simultaneously. The new bud
can return at most one slot on the same side. The charge survives nested
pivots, since a returning slot has already been included in the potential.
-/
namespace UMP.HI.Config
open Finset Reverse.Recorder

section
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {k i j : ℕ} {x y z u v b : V}
    {d : Step2 V} {mask : V → Bool} {f : Fork V}

omit [Fintype V] [DecidableEq F] in
theorem Route.firstArc (r : c.Route s x y f) (p : Forest s) (orig : Origins s)
    (lx : s.labeled x = true) (ly : s.labeled y = true)
    (found : s.fork x y = some f) (g : V) (first : f.low.head? = some g) :
    Adj s.A f.right g := by
  have h := (p.walks.arms p.simple lx ly found).2
  have mem : g ∈ f.arms := List.mem_append_right _ (List.mem_of_mem_head? first)
  have ne : s.block g ≠ s.block f.right := fun eq =>
    fork_misses found (p.simple _ lx) (p.simple _ ly)
      (eq.trans (s.fork_spec found).1.symm) mem
  have link : Link s f.right g := by
    cases e : f.low with
    | nil => simp [e] at first
    | cons z l =>
      rw [e] at h first
      cases first
      exact (List.isChain_cons_cons.mp h).1
  obtain ⟨name,parent⟩ := link.resolve_left (Ne.symm ne)
  have un := orig.name _ (r.known _ (f.contains s mem)) name
  have edge := (r.tree g ⟨mem,un⟩).symm
  rwa [parent] at edge

omit [Field F] [Fintype V] [DecidableEq F] in
theorem fork_blocks (p : Forest s) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (found : s.fork x y = some f) (hu : u ∈ f.high) (hv : v ∈ f.low) :
    s.block u ≠ s.block v := by
  obtain ⟨_,⟨a,b,pa,miss⟩,⟨d,e,pd,_⟩,hi,lo⟩ := s.fork_spec found
  have px := p.simple _ lx
  have py := p.simple _ ly
  rw [pa] at px hi
  rw [pd] at py lo
  rw [suffix_of_simple px] at hi
  rw [suffix_of_simple py] at lo
  rw [hi] at hu
  rw [lo] at hv
  intro eq
  have meets : s.meets u y = true := List.any_eq_true.mpr
    ⟨v,by rw [pd]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv),beq_iff_eq.mpr eq⟩
  exact Bool.noConfusion (meets.symm.trans (miss _ hu))

end

variable {V F : Type} [DecidableEq V] {c : Config V} {s t : State V F}
    {d : Step2 V} {w : V}

def freeSide (c : Config V) (s : State V F) (b : Bool) :=
  s.pool.filter (fun z => c.base z = b ∧ s.labeled z = false)

def sideCount (b : Bool) : List (Frozen.Pivot V) → ℕ
  | [] => 0
  | p :: ps => (if (!p.tipRow) = b then 1 else 0) + sideCount b ps

omit [DecidableEq V] in
private theorem free_mono (pool : t.pool = s.pool)
    (keep : ∀ i, s.labeled i = true → t.labeled i = true) (b : Bool) :
    (c.freeSide t b).card ≤ (c.freeSide s b).card := by
  apply card_le_card
  intro i mi
  obtain ⟨m,h,l⟩ := mem_filter.mp mi
  rw [pool] at m
  exact mem_filter.mpr ⟨m,h,Bool.eq_false_iff.mpr fun e => Bool.noConfusion
    (l.symm.trans (keep i e))⟩

private theorem free_pivot (pool : t.pool = d.swap s.pool)
    (keep : ∀ i, s.labeled i = true → t.labeled i = true)
    (bud : c.base d.bud = !d.tipRow)
    (g : d.g ∈ c.freeSide s (!d.tipRow)) (v : w ∈ c.freeSide s (!d.tipRow))
    (diff : d.g ≠ w) (new : t.labeled w = true) (b : Bool) :
    (c.freeSide t b).card + (if (!d.tipRow) = b then 1 else 0) ≤ (c.freeSide s b).card := by
  have sub : c.freeSide t b ⊆ insert d.bud (c.freeSide s b \ {d.g,w}) := by
    intro i mi
    obtain ⟨m,h,l⟩ := mem_filter.mp mi
    rw [pool,Step2.swap] at m
    rcases mem_insert.mp m with e|old
    · exact mem_insert.mpr (.inl e)
    obtain ⟨ne,m⟩ := mem_erase.mp old
    have nw : i ≠ w := fun e => Bool.noConfusion ((e ▸ l : t.labeled w = false).symm.trans new)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_filter.mpr ⟨m,h,
      Bool.eq_false_iff.mpr fun e => Bool.noConfusion (l.symm.trans (keep i e))⟩,
      by simp [ne,nw]⟩)
  split
  · next eq =>
    subst b
    have both : ({d.g,w} : Finset V) ⊆ c.freeSide s (!d.tipRow) := insert_subset_iff.mpr ⟨g,singleton_subset_iff.mpr v⟩
    have cap := (card_le_card sub).trans (card_insert_le _ _)
    have two := card_le_card both
    rw [card_sdiff_of_subset both] at cap
    have sz : ({d.g,w} : Finset V).card = 2 := by simp [diff]
    omega
  · next ne =>
    exact card_le_card fun i hi => by
      rcases mem_insert.mp (sub hi) with e|mem
      · exact (ne (bud.symm.trans ((e ▸ (mem_filter.mp hi).2.1 : c.base d.bud = b)))).elim
      exact (mem_sdiff.mp mem).1

variable [Field F] [DecidableEq F] [Fintype V] {k m : ℕ} {M : V → V → F}

theorem free_trace (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (tr : c.Changes c.ChartSource (c.start M) m s) :
    c.Inventory s ∧ ∃ ds, Spec c M (s,ds) ∧
      ∀ b, (c.freeSide s b).card + sideCount b (ds.map Step2.pivot) ≤
        (c.freeSide (c.start M) b).card := by
  induction tr with
  | refl => exact ⟨.start _ _,[],Reverse.Recorder.start c M,fun _ => le_rfl⟩
  | @next i s k t _ step ih =>
    obtain ⟨inv,ds,sp,cap⟩ := ih
    have pre := bank.beforeChart (F := F)
    have good := step.ready.good
    have p := good.2.2.1
    have loc := pre.table s ⟨good,p.tracked.table⟩
    have space := pre.space s good
    have charge (t : State V F) (d : Step2 V) (w : V) (pool : t.pool = d.swap s.pool)
        (keep : ∀ i, s.labeled i = true → t.labeled i = true) (valid : d.Valid c.base s.A)
        (g : d.g ∈ s.pool) (v : w ∈ s.pool) (gw : d.g ≠ w)
        (openG : s.labeled d.g = false) (openW : s.labeled w = false)
        (side : c.base w = c.base d.g) (new : t.labeled w = true) (b : Bool) :
        (c.freeSide t b).card + sideCount b ((d :: ds).map Step2.pivot) ≤
          (c.freeSide (c.start M) b).card := by
      have used := free_pivot pool keep valid.sideB
        (mem_filter.mpr ⟨g,valid.sideG,openG⟩)
        (mem_filter.mpr ⟨v,side.trans valid.sideG,openW⟩) gw new b
      rw [List.map_cons,sideCount,← Nat.add_assoc]
      exact (Nat.add_le_add_right used _).trans (cap b)
    cases step with
    | @grow i j x y _ _ _ slot inp un edge =>
      obtain ⟨fresh,mate,side,_⟩ := loc.virgin inp un
      have my := List.mem_of_getElem? inp
      change c.Inventory (c.discover s k x y (c.model.edge s x (c.mate y))) ∧ _
      refine ⟨inv.discover my mate _,?_⟩
      generalize hs : c.model.discover s k x y (c.model.edge s x ((c.model (F := F)).mate y)) = t
      change c.discover s k x y (c.model.edge s x (c.mate y)) = t at hs
      subst t
      cases flag : c.model.edge s x (c.mate y)
      · refine ⟨ds,sp.keep rfl rfl rfl,fun b => ?_⟩
        exact (Nat.add_le_add_right (free_mono (s := s) (t := c.discover s k x y false) rfl
          (fun z l => by simp [discover,lower,prepare,l]) b) _).trans (cap b)
      · let d := c.make s x y (c.pair y)
        have free := (fresh.fresh y (.inl rfl)).2
        have free' := (fresh.fresh _ (.inr rfl)).2
        refine ⟨d::ds,sp.push x y (c.pair y) rfl rfl rfl,?_⟩
        apply charge _ d (c.mate y) rfl _ (loc.instant_valid space fresh slot edge)
          (inv.ready _ (.inl my) free) (inv.ready _ (.inl mate) free') (ne _ my).symm
          free free' side
        · simp [discover,instant,State.join,lower]
        · intro z l
          simp [discover,instant,State.join,lower,State.pivot,prepare,l]
    | @blossom level i j x y scan kh hh hi hj high low edge sep same =>
      obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
      have lx := (loc.ord.slots _ _ _ high).1
      have ly := (loc.ord.slots _ _ _ low).1
      refine ⟨inv.merge,?_⟩
      generalize hs : c.model.merge s k x y = t
      change c.merge s k x y = t at hs
      subst t
      by_cases eq : f.left = f.right
      · obtain ⟨g,m⟩ := branch eq
        rw [m.merge found]
        let d := c.step s f g
        have valid := m.valid loc.toCore space
        have ymem := m.low loc.toCore r high edge
        obtain ⟨w,ws,lo⟩ : ∃ w ws, f.low = w :: ws := by
          cases hl : f.low with
          | nil => simp [hl] at ymem
          | cons w ws => exact ⟨w,ws,rfl⟩
        have hg := List.mem_of_mem_head? (show g ∈ f.high.head? from m.first)
        have hw : w ∈ f.low := by simp [lo]
        have wm : w ∈ f.arms := List.mem_append_right _ hw
        have we := r.firstArc p good.2.2.2 lx ly found w (by simp [lo])
        rw [← eq] at we
        have old : d.old w := valid.old_of_adj we.symm
        have free : s.labeled g = false := Bool.eq_false_iff.mpr
          (loc.ord.child m.branch valid.old_g valid.gone m.arc.symm).2.2
        have free' : s.labeled w = false := Bool.eq_false_iff.mpr
          (loc.ord.child m.branch old (m.inside (f.contains s wm)) we.symm).2.2
        have side : c.base w = c.base g := by
          have a := loc.bi.flip m.arc
          have b := loc.bi.flip we
          cases h₁ : c.base f.left <;> cases h₂ : c.base g <;> cases h₃ : c.base w <;>
            simp [h₁,h₂,h₃] at a b ⊢
        refine ⟨d::ds,sp.push f.left g (f.inside s) rfl rfl rfl,?_⟩
        apply charge _ d w rfl _ valid
          (inv.ready _ (.inr (m.branch.ancestor _ valid.old_g valid.gone).1) free)
          (inv.ready _ (.inr (r.known _ (f.contains s wm))) free')
          (fun e => fork_blocks p lx ly found hg hw (congrArg s.block e)) free free' side
        · simp [insertArm,State.join,State.install,State.pivot,State.batch_mem,wm,free']
          exact em _
        · intro z l
          simp [insertArm,State.join,State.install,State.pivot,l]
      · rw [reuse_eq eq found]
        refine ⟨ds,sp.keep rfl rfl rfl,fun b => ?_⟩
        exact (Nat.add_le_add_right (free_mono (s := s) (t := c.reuse s k x y f) rfl
          (fun z l => by simp [reuse,State.join,State.install,l]) b) _).trans (cap b)

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Augment Cover Config Meter.Augmented Recorder Finset
variable {F : Type} [Field F] [DecidableEq F] {n r N k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Vertex n r (N+1)) F}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Vertex n r (N+1)))}

theorem scheduleLog_sides (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (stop : (scheduleLog T N k).1.state = (t,ds)) :
    sideCount true (ds.map Step2.pivot) ≤ r ∧ sideCount false (ds.map Step2.pivot) ≤ 2*n := by
  obtain ⟨_,_,sp,walls,_⟩ := scheduleLog_terminal h good bound stop
  obtain ⟨erase,_⟩ := scheduleLog_spec T N k
  rw [schedule_normal h good] at erase
  have state : (execute (Coord.normal h) s N k).1.state = t := by
    rw [← erase,erasure,forget_state,stop]
  have hs := (Coord.independent h s).mpr h.independent
  obtain ⟨_,_,ctx,_⟩ := metered_input hs bound k
  obtain ⟨_,tr⟩ := ctx.1.2.2.2
  rw [state,Coord.active h,chart_normal h good,good,fill_eq] at tr
  let c := setup s Z N
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  obtain ⟨_,es,other,cost⟩ := free_trace (setup_bank bound) ne tr
  rw [sp.pivots_eq other walls.oriented]
  let z := c.start (padded h (N+1))
  have init := initial_parts (s := s) (Z := Z) (padded h (N+1))
  dsimp only at init
  rw [input_size,h.2] at init
  have sub0 : c.freeSide z true ⊆ part c.base 0 z.pool :=
    fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,by simp [(mem_filter.mp hi).2.1]⟩
  have sub1 : c.freeSide z false ⊆ part c.base 1 z.pool :=
    fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,by simp [(mem_filter.mp hi).2.1]⟩
  exact ⟨(Nat.le_add_left _ _).trans ((cost true).trans ((card_le_card sub0).trans init.1)),
    (Nat.le_add_left _ _).trans ((cost false).trans ((card_le_card sub1).trans init.2))⟩

end UMP.HI.Reverse
