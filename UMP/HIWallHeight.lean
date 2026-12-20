import UMP.HIMergeCutClock
import UMP.HIMergeGuard
import UMP.HIRecordedContacts
import UMP.HIReducedFrameMask

/-!
# Heights at the moment of registration

Each block name is the pending bud.  Rank monotonicity bounds both a
label and its parent's level from below by the level of the bud's
parent. The parent clock then gives the local upper bound. Store the
two inequalities at registration and transport only labeled heights
through subsequent mutations. This includes retired labels.
-/

namespace UMP.HI.Config
open Finset

variable {V F : Type} {c : Config V} {s t : State V F} {k m : ℕ}
    {A : V → V → F} {q : V × V} {z b : V} {mask : V → Bool}

/-- The copy equation is needed only for the bud that still lacks a label. -/
def OpenTipHeight (c : Config V) (s : State V F) : Prop :=
  ∀ q ∈ s.dummy, s.labeled q.2 = false →
    s.known q.2 = true ∧ c.height s q.1 = c.height s (s.parent q.2)

/-- The tick is the registration round, not the freeze round. -/
def WallHeight (c : Config V) (s : State V F) : Prop :=
  ∀ H ∈ s.cuts, ∀ q ∈ s.dummy, q.1 ∈ H → q.2 ∉ H → ∀ z ∈ H,
    c.height s q.1 ≤ s.tick H ∧ c.height s q.1 ≤ c.height s z ∧
      c.height s z + c.height s q.1 ≤ 2*s.tick H+1

variable [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]

/-- At birth, a split pair necessarily owns the current block name.
The same argument applies whether this bud was created or inherited. -/
theorem WallHeight.birth (loc : c.Local t) (ord : c.BlockOrder t)
    (clock : c.ParentClock t k) (age : c.ParentStage t k)
    (paths : TipPaths t) (walls : TipWalls t) (copy : c.OpenTipHeight t)
    (reg : s.Register t k mask b) (mem : q ∈ t.dummy)
    (inside : q.1 ∈ cut mask b) (outside : q.2 ∉ cut mask b)
    (mz : z ∈ cut mask b) :
    c.height t q.1 ≤ t.tick (cut mask b) ∧ c.height t q.1 ≤ c.height t z ∧
      c.height t z + c.height t q.1 ≤ 2*t.tick (cut mask b)+1 := by
  have blk := (paths _ mem).2.1 _ (walls.own _ mem)
  have atBud : t.block q.2 = b := blk.symm.trans (reg.rewrite (State.in_cut.mp inside).1)
  have bud : q.2 = b := by
    by_contra ne
    apply outside
    refine State.in_cut.mpr ⟨Bool.eq_true_of_not_eq_false (fun off => ?_),ne⟩
    exact Bool.noConfusion (off.symm.trans (reg.repr _ ((reg.stay off).symm.trans atBud)))
  have tip : c.height t q.1 = c.height t (t.parent b) := by
    have eq := (copy _ mem (bud.symm ▸ reg.bud.2)).2
    rwa [bud] at eq
  obtain ⟨inz,diff⟩ := State.in_cut.mp mz
  have lab := reg.assign z inz diff
  have known : t.known z = true := Bool.eq_true_of_not_eq_false fun blank =>
    diff ((loc.fixed z blank).symm.trans (reg.rewrite inz))
  have floor : c.floorRank t z = c.rank t (t.parent b) := by
    rw [floorRank,reg.rewrite inz]
  have root : t.labeled (t.parent b) = true := loc.ord.pred _ reg.bud.1
  have low := loc.budget.monotone root lab (floor.symm.trans_le (ord.label _ lab))
  have pred : t.labeled (t.parent z) = true := loc.ord.pred _ known
  have par := loc.budget.monotone root pred (floor.symm.trans_le (ord.parent _))
  simp only [tip,reg.tick,ite_true]
  exact ⟨age _ reg.bud.1,low,(Nat.add_le_add_left par _).trans (clock _ known lab)⟩

/-- Separate permanence on prior cuts from the facts specific to a new
registration. A fresh tip cannot have been labeled previously. -/
structure WallMove (c : Config V) (s t : State V F) (k : ℕ) : Prop where
  copy : c.OpenTipHeight t
  stable : ∀ x, s.labeled x = true → c.height t x = c.height s x
  prior : ∀ q ∈ t.dummy, s.labeled q.1 = true → q ∈ s.dummy
  edit : (t.cuts = s.cuts ∧ t.tick = s.tick) ∨ ∃ mask b, s.Register t k mask b

theorem WallMove.pivot {d : Step2 V} (loc : c.Local s) (paths : TipPaths s)
    (before : c.OpenTipHeight s) (oldNames : ∀ z, s.known z = true → d.old z)
    (data : c.PivotData s t k d)
    (ins : t.dummy = insert (d.tip,d.bud) s.dummy) : c.WallMove s t k := by
  have ext := data.extension
  refine ⟨?_,fun _ lab => ext.prior lab,?_,.inr ⟨_,_,data.register⟩⟩
  · intro e mem un
    rw [ins] at mem
    rcases mem_insert.mp mem with rfl|old
    · refine ⟨data.register.bud.1,?_⟩
      change c.height t d.tip = c.height t (t.parent d.bud)
      rw [data.first,ext.prior ext.anchor,ext.level _ (.inr rfl),ext.toSplice.level_tip]
    · have no : s.labeled e.2 = false := Bool.eq_false_iff.mpr fun l =>
        Bool.noConfusion (un.symm.trans (data.register.keep _ l))
      obtain ⟨known,eq⟩ := before _ old no
      have diff : e.2 ≠ d.bud := (oldNames _ known).1
      have out : d.inside e.2 = false := Bool.eq_false_iff.mpr fun hit =>
        Bool.noConfusion (un.symm.trans (data.register.assign _ hit diff))
      refine ⟨data.known _ known,?_⟩
      rw [(data.external _ out).2,ext.prior (paths _ old).1,
        ext.prior (show s.labeled (s.parent e.2) = true from loc.ord.pred _ known),eq]
  · intro e mem lab
    rw [ins] at mem
    exact (mem_insert.mp mem).resolve_left fun eq => (ext.fresh _ lab).2 (congrArg Prod.fst eq)

theorem WallMove.plain {u y : V} (loc : c.Local s) (paths : TipPaths s)
    (before : c.OpenTipHeight s) (p : c.Virgin s y) :
    c.WallMove s (c.plain s u y) k := by
  let t := c.plain s u y
  have stable (x) (hx : s.labeled x = true) : c.height t x = c.height s x := by
    simp [t,Config.plain,lower,prepare,height,(p.away (.inl hx)).2]
  refine ⟨?_,stable,fun _ m _ => m,.inl ⟨rfl,rfl⟩⟩
  intro e mem un
  have no : s.labeled e.2 = false := by
    apply Bool.eq_false_iff.mpr
    intro lab
    simp [Config.plain,lower,prepare,lab] at un
  obtain ⟨known,eq⟩ := before _ mem no
  obtain ⟨a,b⟩ := p.away (.inr known)
  have par : t.parent e.2 = s.parent e.2 := by simp [t,Config.plain,lower,prepare,pair,a,b]
  change t.known e.2 = true ∧ c.height t e.1 = c.height t (t.parent e.2)
  refine ⟨by simp [t,Config.plain,lower,prepare,known],?_⟩
  rw [par,stable _ (paths _ mem).1,stable (s.parent e.2) (loc.ord.pred _ known),eq]

theorem WallMove.reuse {x y : V} {f : Fork V} (loc : c.Local s) (paths : TipPaths s)
    (before : c.OpenTipHeight s) (bud : Inherit s f) :
    c.WallMove s (c.reuse s k x y f) k := by
  let t := c.reuse s k x y f
  have reg := bud.register c k x y
  have stable (z) (l : s.labeled z = true) : c.height t z = c.height s z :=
    congrArg (Path.level c.real) (State.install_old (c := c) (paths := s.armsPath f x y)
      (ret := none) (State.old_batch (c := c) (f := f) l)).1
  refine ⟨?_,stable,fun _ m _ => m,.inr ⟨_,_,reg⟩⟩
  intro e mem un
  have no : s.labeled e.2 = false := Bool.eq_false_iff.mpr fun lab =>
    Bool.noConfusion (un.symm.trans (reg.keep _ lab))
  obtain ⟨known,eq⟩ := before _ mem no
  change s.known e.2 = true ∧ c.height t e.1 = c.height t (s.parent e.2)
  rw [stable _ (paths _ mem).1,stable (s.parent e.2) (loc.ord.pred _ known)]
  exact ⟨known,eq⟩

theorem WallMove.step (bank : c.Bank) (before : c.OpenTipHeight s)
    (paths : TipPaths s) (quiet : s.Quiet)
    (step : c.model.Mutation c.ChartSource s k t) : c.WallMove s t k := by
  have pre := bank.beforeChart (F := F)
  have good := step.ready.good
  have p := good.2.2.1
  have loc := pre.table s ⟨good,p.tracked.table⟩
  have sp := pre.space s good
  cases step with
  | @grow i j u y _ _ _ slot inp un edge =>
    have line := (loc.virgin inp un).1
    have lab : s.labeled u = true := (loc.ord.slots _ _ _ slot).1
    change c.WallMove s (c.discover s k u y (c.model.edge s u (c.mate y))) k
    cases flag : c.model.edge s u (c.mate y) with
    | false => exact .plain loc paths before line
    | true =>
      let d := c.make s u y (c.pair y)
      have v : c.PivotData s (c.instant s k u y d) k d :=
        immediate_data loc sp line rfl lab (edge_iff.mp edge) (edge_iff.mp flag)
      exact .pivot loc paths before (fun _ known => sp.old (.inr known)) v rfl
  | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    change c.WallMove s (c.merge s k x y) k
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      exact .pivot loc paths before (fun _ known => sp.old (.inr known))
        (m.pivot_data loc sp r quiet) rfl
    · rw [reuse_eq eq found]
      have tr := p.tracked
      have ent := p.walks.entry p.simple tr.dormant tr.names found
      have bud := tr.names.inherit_of_entry tr.exits tr.dormant p.simple found eq r.known ent
      exact .reuse loc paths before bud

theorem WallHeight.step (h : c.WallHeight s) (w : c.WallMove s t k)
    (old : TipWalls s) (loc : c.Local t) (ord : c.BlockOrder t)
    (clock : c.ParentClock t k) (age : c.ParentStage t k)
    (paths : TipPaths t) (walls : TipWalls t) : c.WallHeight t := by
  intro H cutH q mem inside outside z mz
  have prior (m : H ∈ s.cuts) (same : t.tick H = s.tick H) :
      c.height t q.1 ≤ t.tick H ∧ c.height t q.1 ≤ c.height t z ∧
        c.height t z + c.height t q.1 ≤ 2*t.tick H+1 := by
    have label := old.marked H m q.1 inside
    rw [same,w.stable _ label,w.stable _ (old.marked H m z mz)]
    exact h H m q (w.prior _ mem label) inside outside _ mz
  rcases w.edit with ⟨cuts,tick⟩|⟨mask,b,reg⟩
  · exact prior (cuts ▸ cutH) (congrFun tick H)
  by_cases eq : H = cut mask b
  · subst H
    exact birth loc ord clock age paths walls w.copy reg mem inside outside mz
  rw [reg.cuts] at cutH
  exact prior ((mem_insert.mp cutH).resolve_left eq) (by simp [reg.tick,eq])

theorem WallHeight.trace (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (inv : ∀ y ∈ c.input, c.mate (c.mate y) = y)
    (init : c.StageData (c.start A)) (tr : c.Changes c.ChartSource (c.start A) m s) :
    c.WallHeight s ∧ c.OpenTipHeight s := by
  induction tr with
  | refl => simp [WallHeight,OpenTipHeight,Config.start]
  | @next m a l b prev step ih =>
    have src := step.ready.good
    have pre := bank.beforeChart (F := F)
    have post := chart_after_step bank ne inv init prev step
    have move := WallMove.step bank ih.2 (TipPaths.trace bank prev)
      (init.trace bank prev).2.1 step
    obtain ⟨clock,age,after⟩ := ParentClock.before bank init prev step
    have loc := pre.table _ ⟨src,src.2.2.1.tracked.table⟩
    refine ⟨ih.1.step move (TipWalls.trace bank prev)
      (pre.table _ ⟨post,post.2.2.1.tracked.table⟩) post.1.2.2 ?_ after
      (TipPaths.trace bank (.next prev step)) (TipWalls.trace bank (.next prev step)),move.copy⟩
    cases step with
    | grow _ _ _ slot inp un edge =>
      exact clock.grow loc (pre.space _ src) slot inp un edge after
    | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
      have check : c.MergeScan a l x y :=
        ⟨h,i,j,scan,kh,hh,hi,hj,high,low,edge,sep,same⟩
      exact (check.clock bank clock age after).1

end UMP.HI.Config

namespace UMP.Frozen.Chart
open Finset

/-- Deleting zero-weight cuts does not alter any local deadline. -/
theorem positivePart_nodeTime {V : Type} [DecidableEq V] {D : Chart V}
    (hw : ∀ H ∈ D.cuts, 0 ≤ D.weight H) (H : Finset V) :
    D.positivePart.nodeTime H = D.nodeTime H := by
  unfold nodeTime positivePart
  simp only [sum_filter]
  congr 2
  refine sum_congr rfl fun K hK => ?_
  by_cases h : 0 < D.weight K
  · simp [h]
  · have z := le_antisymm (le_of_not_gt h) (hw K hK)
    simp [z]

end UMP.Frozen.Chart

namespace UMP.HI.Config
open Finset Frozen
variable {V F : Type} [DecidableEq V] {c : Config V} {t : State V F} {j : ℕ}

theorem WallHeight.freeze (w : c.WallHeight t) [Field F] (walls : TipWalls t)
    (clock : (c.frozen t j).Clock (c.view t).time)
    {C : Finset V} (hc : C ∈ (c.frozen t j).positivePart.cuts)
    {q} (hq : q ∈ (c.view t).retained j t.dummy) (inside : q.1 ∈ C)
    (outside : q.2 ∉ C) {z : V} (mz : z ∈ C) :
    let D := (c.frozen t j).positivePart
    0 ≤ D.level q.1 ∧ 2*D.level q.1 < D.nodeTime C ∧
      D.level q.1 ≤ D.level z ∧ D.level z ≤ D.nodeTime C - D.level q.1 := by
  have h : C ∈ t.cuts := (mem_filter.mp hc).1
  have atLevel (x) (m : x ∈ C) : (c.frozen t j).positivePart.level x =
      (c.height t x : ℤ) := by
    change Model.Status.price j (c.status t x) = _
    simp [status,walls.marked C h x m,Model.Status.price]
  have eq : (c.frozen t j).positivePart.nodeTime C = 2*(t.tick C : ℤ)+1 :=
    (Chart.positivePart_nodeTime clock.nonnegative _).trans (clock.node _ h)
  obtain ⟨lo,low,high⟩ := w _ h _ (mem_filter.mp hq).1 inside outside _ mz
  dsimp only
  rw [eq,atLevel _ inside,atLevel _ mz]
  omega

end UMP.HI.Config

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse

variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

/-- All coordinates in every positive cut, on the returned log itself.
Neither survival of the coordinate nor a witness support is required. -/
theorem local_height_range (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    {C} (hc : C ∈ cuts s Z t j) {q} (hq : q ∈ keptPairs s Z t j)
    (inside : q.1 ∈ C) (outside : q.2 ∉ C) {z} (mz : z ∈ C) :
    let D := ((setup s Z N).frozen t j).positivePart
    0 ≤ D.level q.1 ∧ 2*D.level q.1 < D.nodeTime C ∧
      D.level q.1 ≤ D.level z ∧ D.level z ≤ D.nodeTime C - D.level q.1 := by
  have normal := (scheduleLog_hit hit).1
  rw [schedule_normal h good] at normal
  have hs := (Coord.independent h s).mpr h.independent
  obtain ⟨_,tr⟩ := (hit_data hs bound normal).1.1.2.2.2
  have ranges := (WallHeight.trace (setup_bank bound)
    (fun y hy => (setup_lines.distinct y hy).symm) setup_lines.inv (input_stage hs N) tr).1
  have clk := (hit_frozen_input hs bound normal).1
  rw [Coord.active h] at ranges clk
  exact ranges.freeze (hit_tip_walls hs bound normal) clk hc hq inside outside mz

end UMP.HI.PhaseLink.Reduced
