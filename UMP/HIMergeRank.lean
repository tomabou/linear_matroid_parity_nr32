import UMP.HIArmBirthFailure

/-!
# The actual guarded merge below the rank of its high contact

The labels assigned from the old pool come *strictly later* than both
contacts. This includes labels omitted from the live list. A new tip
need not come later, so handle it by the short-fragment lemma instead.
-/

namespace UMP.HI.Config
open Reverse

variable {V F : Type} [DecidableEq V] [Field F] {s t w : State V F}
    {x y z u v : V} {c : Config V} {k h i j q m : ℕ} {f : Fork V}
    {A : V → V → F} {U W : Finset V}

def TerminalsBelow (c : Config V) (s : State V F) (q : ℕ) :=
  ∀ z, s.labeled z = true → s.retired z = false → c.rank s z ≤ q → c.ArmTerminal s z

variable [Fintype V] [DecidableEq F]

theorem TerminalsBelow.split (h : c.TerminalsBelow s q) (core : c.Core s)
    (lx : s.labeled x = true) (rx : s.retired x = false) (le : c.rank s x ≤ q) :
    ∃ z, SplitArm c s z x (s.path x) := by
  suffices ∀ n, ∀ y, s.labeled y = true → s.retired y = false → c.rank s y ≤ q →
      c.rank s y < n → ∃ z, SplitArm c s z y (s.path y) from
    this _ _ lx rx le (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ _ _ e => (Nat.not_lt_zero _ e).elim
  | succ n ih =>
    intro y ly ry l b
    have e := h _ ly ry l
    rcases e.cut with eq|⟨a,bd,r,p⟩
    · rw [eq]
      exact ⟨_,.last e.inner⟩
    have lt := bd.lt core
    obtain ⟨z,prior⟩ := ih _ (core.ord.pred _ bd.known) r (lt.le.trans l)
      (lt.trans_le (Nat.le_of_lt_succ b))
    rw [p]
    exact ⟨z,append_piece prior bd.known rfl lt bd.later e.inner⟩

/-- Retain the concrete inspecting cursor, including both slot indices. -/
def MergeScan (c : Config V) (s : State V F) (k : ℕ) (x y : V) :=
  ∃ h i j, c.model.Inspecting c.ChartSource k h i j s ∧ k < h ∧ h ≤ 2*k+1 ∧
    i < (c.model (F := F)).width ∧ j < (c.model (F := F)).width ∧
    c.model.vl s h i = some x ∧ c.model.vl s (2*k+1-h) j = some y ∧
    c.model.edge s x y = true ∧ c.model.separate s x y = true ∧ c.model.sameRoot s x y = true

theorem MergeScan.step (h : c.MergeScan s k x y) :
    c.model.Mutation c.ChartSource s k (c.merge s k x y) := by
  obtain ⟨_,_,_,scan,kh,hh,hi,hj,high,low,edge,sep,same⟩ := h
  exact .blossom scan kh hh hi hj high low edge sep same

omit [Field F] [Fintype V] [DecidableEq F] in
/-- Read the height formula even without an age bound for unrelated labels. -/
theorem armsPath_grant (hh : h ≤ 2*k+1)
    (high : Path.At c.real (w.path x) h) (low : Path.At c.real (w.path y) (2*k+1-h))
    (pre : split c.real (w.path (chosen f x y z)) z (c.height s (s.parent z))) :
    Path.level c.real (w.armsPath f x y z) = 2*k+1-c.height s (s.parent z) := by
  obtain ⟨a,b,eq,fr,m⟩ := pre
  by_cases top : z ∈ f.high
  · simp only [chosen,top,ite_true] at eq
    rw [eq] at high
    simp only [State.armsPath,top,ite_true,eq]
    have := (Path.Turn.of_split fr m high low).upper.2
    omega
  · simp only [chosen,ite_eq_right top] at eq
    rw [eq] at low
    simp only [State.armsPath,ite_eq_right top,eq]
    have := (Path.Turn.of_split fr m low high).upper.2
    omega

/-- The old parent is no higher than the low contact. Thus the new
label is at least as high as the high contact. Compare positions in a tie. -/
theorem Route.batch_after (r : c.Route s x y f) (core : c.Core s)
    (ly : s.labeled y = true) (ey : c.height s y = 2*k+1-h)
    (edge : c.model.edge s x y = true) (arr : arrivals s f z)
    (hh : h ≤ 2*k+1)
    (high : Path.At c.real (w.path x) h) (low : Path.At c.real (w.path y) (2*k+1-h))
    (pre : split c.real (w.path (chosen f x y z)) z (c.height s (s.parent z)))
    (path : t.path z = w.armsPath f x y z) (ex : c.height t x = h)
    (pos : t.pos x < t.pos z) : c.rank t x < c.rank t z := by
  have lp := core.ord.pred _ (r.known _ (f.contains s arr.1))
  have le : c.height s (s.parent z) ≤ c.height s y :=
    core.ord.monotone _ _ lp ly (r.parentLow core ly edge arr)
  have ge : c.height t x ≤ c.height t z := by
    rw [ex,height,path,armsPath_grant hh high low pre]
    omega
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (t.bound+1) ge) pos

theorem MergeScan.batch_rank_gt_contact (h : c.MergeScan s k x y) (bank : c.Bank)
    (pend : Pending s z) (lz : (c.merge s k x y).labeled z = true) :
    c.rank (c.merge s k x y) x < c.rank (c.merge s k x y) z := by
  obtain ⟨b,i,j,scan,kh,hh,hi,hj,high,low,edge,sep,same⟩ := h
  have pre := bank.beforeChart (F := F)
  have p := scan.good.2.2.1
  have loc := pre.table _ ⟨scan.good,p.tracked.table⟩
  obtain ⟨lx,ex⟩ := loc.ord.slots _ _ _ high
  obtain ⟨ly,ey⟩ := loc.ord.slots _ _ _ low
  obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
  by_cases eq : f.left = f.right
  · obtain ⟨g,m⟩ := branch eq
    rw [m.merge found] at lz ⊢
    let d := c.step s f g
    let w := s.pivot d
    let t := c.insertArm s k x y f d
    have oz : d.old z := (pre.space _ scan.good).old (.inr pend.1)
    have mem : z ∈ w.batch c f := by
      change (s.labeled z || z == d.tip || (w.batch c f).contains z) = true at lz
      simpa [pend.2,oz.2] using lz
    have arr : arrivals s f z := ⟨(State.batch_mem.mp mem).1,pend.2⟩
    have lab : s.labeled (chosen f x y z) = true := by unfold chosen; split <;> assumption
    have top : Path.At c.real (w.path x) b := ex ▸ loc.pivot_mass m.splice lx
    have bot : Path.At c.real (w.path y) (2*k+1-b) := ey ▸ loc.pivot_mass m.splice ly
    have ext : c.Extension s t d := m.splice.extend
    obtain ⟨path,_,pos⟩ := State.install_new (c := c) (paths := w.armsPath f x y)
      (ret := some (d.g,d.bud)) mem
    refine r.batch_after (t := t) loc.toCore ly ey edge arr hh top bot
      (r.after m.splice m.same rfl arr oz lab) path ((ext.prior lx).trans ex) ?_
    have px : t.pos z = s.bound + 1 + (w.batch c f).idxOf z := pos
    have lim := loc.budget _ lx
    rw [px,ext.pos _ (.inl lx),State.shift,ite_eq_right (ext.fresh _ lx).2]
    split <;> omega
  · rw [reuse_eq eq found] at lz ⊢
    have mem : z ∈ s.batch c f := by
      change (s.labeled z || (s.batch c f).contains z) = true at lz
      simpa [pend.2] using lz
    obtain ⟨path,_,pos⟩ := State.install_new (c := c) (paths := s.armsPath f x y)
      (ret := none) mem
    obtain ⟨px,ix⟩ := State.install_old (c := c) (paths := s.armsPath f x y)
      (ret := none) (State.old_batch (c := c) (f := f) lx)
    have arr : arrivals s f z := State.batch_mem.mp mem
    have top : Path.At c.real (s.path x) b := ex ▸ loc.mass _ lx
    have bot : Path.At c.real (s.path y) (2*k+1-b) := ey ▸ loc.mass _ ly
    exact r.batch_after (t := c.reuse s k x y f) loc.toCore ly ey edge arr hh top bot
      (r.before arr) path ((congrArg (Path.level c.real) px).trans ex)
      (ix.trans_lt (((loc.budget _ lx).trans_le (Nat.le_add_right _ _)).trans_eq pos.symm))

theorem MergeScan.contacts (h : c.MergeScan s k x y) (bank : c.Bank) :
    s.labeled x = true ∧ s.labeled y = true ∧ c.height s y < c.height s x := by
  obtain ⟨b,i,j,scan,kh,hh,hi,hj,high,low,edge,sep,same⟩ := h
  have core := bank.beforeChart.core _ scan.good
  obtain ⟨lx,ex⟩ := core.ord.slots _ _ _ high
  obtain ⟨ly,ey⟩ := core.ord.slots _ _ _ low
  refine ⟨lx,ly,?_⟩
  change (c.tree s).level y < (c.tree s).level x
  omega

theorem MergeScan.stable (h : c.MergeScan s k x y) (bank : c.Bank)
    (lz : s.labeled z = true) :
    (c.merge s k x y).labeled z = true ∧ c.height (c.merge s k x y) z = c.height s z := by
  obtain ⟨b,i,j,scan,kh,hh,hi,hj,high,low,edge,sep,same⟩ := h
  have pre := bank.beforeChart (F := F)
  obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
  by_cases eq : f.left = f.right
  · obtain ⟨g,m⟩ := branch eq
    rw [m.merge found]
    have ext : c.Extension s (c.insertArm s k x y f (c.step s f g)) (c.step s f g) :=
      m.splice.extend
    refine ⟨?_,ext.prior lz⟩
    change (s.labeled z || _ || _) = true
    simp [lz]
  · rw [reuse_eq eq found]
    refine ⟨?_,congrArg (Path.level c.real) (State.install_old (c := c)
      (paths := s.armsPath f x y) (ret := none) (State.old_batch (c := c) (f := f) lz)).1⟩
    change (s.labeled z || _) = true
    simp [lz]

theorem MergeScan.contact_lt (h : c.MergeScan s k x y) (bank : c.Bank) :
    c.rank (c.merge s k x y) y < c.rank (c.merge s k x y) x := by
  obtain ⟨lx,ly,lt⟩ := h.contacts bank
  obtain ⟨l,u⟩ := h.stable bank lx
  obtain ⟨r,v⟩ := h.stable bank ly
  have b := (bank.beforeChart.maintain h.step h.step.ready.good.2.2.1.tracked.table).budget
  exact lt_of_not_ge fun le => lt.not_ge (u ▸ v ▸ b.monotone l r (c := c) le)

theorem MergeScan.found (h : c.MergeScan s k x y) (bank : c.Bank)
    (found : s.fork x y = some f) :
    c.Route s x y f ∧ (f.left = f.right → ∃ g, c.NewArm s f g) := by
  obtain ⟨b,i,j,scan,kh,hh,hi,hj,high,low,edge,sep,same⟩ := h
  obtain ⟨a,e,r,branch⟩ :=
    (bank.beforeChart.shape scan kh hh hi hj high low edge sep same).found
  cases Option.some.inj (e.symm.trans found)
  exact ⟨r,branch⟩

omit [Fintype V] [DecidableEq F] [DecidableEq V] in
theorem Entry.unique_child (e : Entry s) (l : s.labeled x = true)
    (pz : Pending s z) (pv : Pending s v) (mz : z ∈ s.path x) (mv : v ∈ s.path x)
    (eq : s.parent z = s.parent v) : z = v := by
  obtain ⟨_,a⟩ := e.path _ l z pz mz
  obtain ⟨_,b⟩ := e.path _ l v pv mv
  rw [eq] at a
  exact (List.cons.inj (List.append_cancel_left (a.symm.trans b))).1

/-- Equal parents are possible only at a joint. The first vertex of
the high arm then retires. There is no arbitrary tie among live arrivals. -/
theorem MergeScan.tie_retired (h : c.MergeScan s k x y) (bank : c.Bank)
    (found : s.fork x y = some f) (az : arrivals s f z) (av : arrivals s f v)
    (eq : s.parent z = s.parent v) (diff : z ≠ v) :
    (c.merge s k x y).retired z = true ∨ (c.merge s k x y).retired v = true := by
  obtain ⟨lx,ly,_⟩ := h.contacts bank
  obtain ⟨r,br⟩ := h.found bank found
  have p := h.step.ready.good.2.2.1
  have e := h.step.ready.good.1.1.entry
  have px := p.simple _ lx
  have py := p.simple _ ly
  obtain ⟨bl,_,_,hi,lo⟩ := s.fork_spec found
  obtain ⟨a,b⟩ := p.walks.arms p.simple lx ly found
  have pen (u) (arr : arrivals s f u) : Pending s u := ⟨r.known _ (f.contains s arr.1),arr.2⟩
  have mh (u) (mem : u ∈ f.high) : u ∈ s.path x := tail_sub (hi ▸ mem)
  have ml (u) (mem : u ∈ f.low) : u ∈ s.path y := tail_sub (lo ▸ mem)
  have away (u) (arr : arrivals s f u) : s.block f.left ≠ s.block u :=
    fun d => fork_misses found px py d.symm arr.1
  have kill (u w) (au : arrivals s f u) (aw : arrivals s f w)
      (hu : u ∈ f.high) (hw : w ∈ f.low) (equal : s.parent u = s.parent w) :
      (c.merge s k x y).retired u = true := by
    have pu := (enter a hu (away _ au)).2
    have pw := (enter b hw (by rw [← bl]; exact away _ aw)).2
    rw [p.tracked.names.waiting _ au.2,List.mem_cons] at pu
    rw [p.tracked.names.waiting _ aw.2,List.mem_cons,← equal] at pw
    have left : s.parent u = f.left := by
      refine pu.resolve_right fun m => ?_
      rcases pw with d|n
      · exact fork_misses found px py ((congrArg s.block d).trans bl.symm)
          (List.mem_append_left _ m)
      · exact high_apart found px _ m (ml _ n)
    have right : s.parent u = f.right :=
      pw.resolve_right fun n => fork_misses found px py (congrArg s.block left)
        (List.mem_append_right _ n)
    obtain ⟨g,bloom⟩ := br (left.symm.trans right)
    obtain ⟨q,path⟩ := e.path _ lx u (pen _ au) (mh _ hu)
    obtain ⟨l,last⟩ := p.walks.ends _ (p.tracked.exits.last found)
    rw [left,last,List.append_assoc,List.singleton_append] at path
    have hd := bloom.first
    rw [path] at px hi
    rw [hi,suffix_of_simple px] at hd
    have same : u = g := Option.some.inj hd
    rw [bloom.merge found]
    change (s.retired u || u == g) = true
    simp [same]
  rcases List.mem_append.mp az.1 with hz|hz <;> rcases List.mem_append.mp av.1 with hv|hv
  · exact (diff (e.unique_child lx (pen _ az) (pen _ av) (mh _ hz) (mh _ hv) eq)).elim
  · exact .inl (kill z v az av hz hv eq)
  · exact .inr (kill v z av az hv hz eq.symm)
  · exact (diff (e.unique_child ly (pen _ az) (pen _ av) (ml _ hz) (ml _ hv) eq)).elim

/-- Obtain the postcondition at the mutation itself, even if the
remaining trace is empty. -/
theorem MergeScan.chart (h : c.MergeScan s k x y) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) (inv : ∀ y ∈ c.input, c.mate (c.mate y) = y)
    (init : c.StageData (c.start A)) (tr : c.Changes c.ChartSource (c.start A) m s) :
    c.ChartSource (c.merge s k x y) := by
  have pre := bank.beforeChart (F := F)
  have step := h.step
  have ok := step.ready.good
  have p := ok.2.2.1
  have first := ((init.trace bank tr).next pre step p ok.1.1.places).2
  refine ⟨⟨pre.labels bank ne inv step p ok.1.1,first,
    pre.blockOrder ne step p ok.2.2.2 ok.1.2.2⟩,?_,pre.forest ne step p,
    pre.origins ne step p ok.2.2.2⟩
  obtain ⟨b,i,j,scan,kh,hh,hi,hj,high,low,edge,sep,same⟩ := h
  exact (ok.2.1.blossom bank (pre.core _ ok)
    (pre.shape scan kh hh hi hj high low edge sep same) high edge sep k).1

theorem MergeScan.merge_terminals_below (h : c.MergeScan s k x y) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) (init : c.StageData (c.start A))
    (tr : c.Changes c.ChartSource (c.start A) m s) (old : c.Terminals s)
    (ok : c.ChartSource (c.merge s k x y)) :
    c.TerminalsBelow (c.merge s k x y) (c.rank (c.merge s k x y) x) := by
  intro z lz rz le
  cases un : s.labeled z with
  | true =>
    have alive := ((ArmStep.mutation bank ne h.step).live _ un).symm.trans rz
    exact ArmTerminal.old bank ne h.step (State.LiveSlots.trace bank ne tr).2
      (old _ un alive) (ArmParts.trace bank ne tr _ un alive)
  | false =>
    cases kz : s.known z with
    | true => exact ((h.batch_rank_gt_contact bank ⟨kz,un⟩ lz).not_ge le).elim
    | false =>
      obtain ⟨⟨P,a,ua,path⟩,form⟩ := fresh_short bank ne h.step kz un lz rz
      have all := tr.next h.step
      obtain ⟨_,_,_,_,facts,_⟩ := init.trace bank all
      have inner : InnerPiece (c.merge s k x y) z := by
        rcases form with one|⟨u,v,e⟩
        · exact .single lz rz one
        exact (ArmParts.trace bank ne all _ lz rz).three ok lz rz e
      exact ArmTerminal.pending bank ne all ok facts.active inner ua path

theorem MergeScan.reflect_rank (h : c.MergeScan s k x y) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) (lu : s.labeled u = true) (lv : s.labeled v = true)
    (le : c.rank (c.merge s k x y) u ≤ c.rank (c.merge s k x y) v) :
    c.rank s u ≤ c.rank s v := by
  have pre := bank.beforeChart (F := F)
  have step := h.step
  have ok := step.ready.good
  have p := ok.2.2.1
  have loc := pre.locations step p ok.1.1.places
  have bound := (pre.maintain step p.tracked.table).budget
  have move := ArmStep.mutation bank ne step
  by_contra! bad
  exact bad.ne (congrArg (c.rank s)
    (loc.pos.rank bound (c := c) (move.labeled _ lv) (move.labeled _ lu)
      (le_antisymm (move.keep _ _ lv lu bad.le) le)))

theorem MergeScan.low_old (h : c.MergeScan s k x y) (bank : c.Bank)
    (ku : s.known u = true) (lu : (c.merge s k x y).labeled u = true)
    (le : c.rank (c.merge s k x y) u ≤ c.rank (c.merge s k x y) x) :
    s.labeled u = true :=
  Bool.eq_true_of_not_eq_false fun e => (h.batch_rank_gt_contact bank ⟨ku,e⟩ lu).not_ge le

theorem MergeScan.old_contact (h : c.MergeScan s k x y) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) (init : c.StageData (c.start A))
    (tr : c.Changes c.ChartSource (c.start A) m s)
    (lu : s.labeled u = true) (lv : s.labeled v = true)
    (ru : c.rank (c.merge s k x y) u ≤ c.rank (c.merge s k x y) x)
    (rv : c.rank (c.merge s k x y) v ≤ c.rank (c.merge s k x y) y)
    (sep : s.block u ≠ s.block v) (adj : Adj (c.merge s k x y).A u v) : u = x ∧ v = y := by
  obtain ⟨lx,ly,_⟩ := h.contacts bank
  have a := h.reflect_rank bank ne lu lx ru
  have b := h.reflect_rank bank ne lv ly rv
  have move := ArmStep.mutation bank ne h.step
  rw [Adj,move.coeff _ _ lu lv,move.coeff _ _ lv lu] at adj
  obtain ⟨_,_,_,scan,kh,hh,_,_,high,low,_⟩ := h
  exact (init.trace bank tr).first_contact (bank.beforeChart.core _ scan.good)
    scan.good.2.2.1.tracked.table.budget scan kh hh high low lu lv a b sep adj

theorem MergeScan.merge_cross_order (h : c.MergeScan s k x y) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) (init : c.StageData (c.start A))
    (tr : c.Changes c.ChartSource (c.start A) m s)
    (known : ∀ i ∈ U, s.known i = true) (other : ∀ j ∈ W, s.known j = true)
    (sep : ∀ i ∈ U, ∀ j ∈ W, s.block i ≠ s.block j) :
    Reverse.CrossOrder c (c.merge s k x y) x y U W := by
  intro u mu v mv lu lv ru rv adj
  exact h.old_contact bank ne init tr (h.low_old bank (known _ mu) lu ru)
    (h.low_old bank (other _ mv) lv (rv.trans (h.contact_lt bank).le)) ru rv (sep _ mu _ mv) adj

omit [Field F] [Fintype V] [DecidableEq F] in
/-- The separation needed in the asymmetric case extends to the whole
opposite path. Use the occurrence of the name of each block. -/
theorem Forest.fork_sides (p : Forest s) (lx : s.labeled x = true)
    (ly : s.labeled y = true) (found : s.fork x y = some f) :
    (∀ u ∈ f.high, ∀ v ∈ s.path y, s.block u ≠ s.block v) ∧
    (∀ u ∈ s.path x, ∀ v ∈ f.low, s.block u ≠ s.block v) := by
  have px := p.simple _ lx
  have py := p.simple _ ly
  obtain ⟨a,b⟩ := p.walks.arms p.simple lx ly found
  constructor
  · intro u mu v mv same
    have diff : s.block f.left ≠ s.block u := fun e =>
      fork_misses found px py e.symm (List.mem_append_left _ mu)
    have mem := ((p.walks.path _ ly).closed mv).1
    rw [← same] at mem
    exact high_apart found px _ (enter a mu diff).1 mem
  · intro u mu v mv same
    have diff : s.block f.right ≠ s.block v := fun e =>
      fork_misses found px py (e.symm.trans (s.fork_spec found).1.symm) (List.mem_append_right _ mv)
    have mem := ((p.walks.path _ lx).closed mu).1
    rw [same] at mem
    exact p.walks.apart p.simple lx ly found _ (enter b mv diff).1 mem

/-- A new tip cannot see an old labeled vertex. The corresponding
adjacent child of the anchor would have had to be pending. -/
theorem MergeScan.adj_low_path (h : c.MergeScan s k x y) (bank : c.Bank)
    (lz : s.labeled z = true) (lu : s.labeled u = true)
    (mem : v ∈ (c.merge s k x y).path z) (lv : (c.merge s k x y).labeled v = true)
    (le : c.rank (c.merge s k x y) v ≤ c.rank (c.merge s k x y) x)
    (adj : Adj (c.merge s k x y).A u v) : v ∈ s.path z ∧ s.labeled v = true := by
  have good := h.step.ready.good
  have loc := bank.beforeChart.table _ ⟨good,good.2.2.1.tracked.table⟩
  suffices v ∈ s.path z from ⟨this,(loc.paths z lz v this).elim
    (fun kv => h.low_old bank kv lv le) id⟩
  obtain ⟨_,_,_,scan,kh,hh,hi,hj,high,low,edge,sep,same⟩ := h
  obtain ⟨f,found,r,branch⟩ :=
    (bank.beforeChart.shape scan kh hh hi hj high low edge sep same).found
  by_cases eq : f.left = f.right
  · obtain ⟨g,m⟩ := branch eq
    rw [m.merge found] at mem lv adj
    let d := c.step s f g
    let w := s.pivot d
    let t := c.insertArm s k x y f d
    have sp := bank.beforeChart.space _ good
    have old : d.old v := by
      constructor
      · intro ev
        rw [ev] at lv
        exact Bool.noConfusion ((m.register (k := k) loc sp r).bud.2.symm.trans lv)
      · intro ev
        rw [ev] at adj
        have ou := m.splice.fresh _ lu
        have hit := ((m.valid loc.toCore sp).tip ou).mp adj.symm
        exact (loc.ord.child m.branch ou hit.1 hit.2.symm).2.2 lu
    have l : w.labeled z = true := by simp [w,State.pivot,lz]
    have keep : t.path z = w.path z :=
      (State.install_old (c := c) (paths := w.armsPath f x y)
        (ret := some (d.g,d.bud)) (State.old_batch (c := c) (f := f) l)).1
    rw [keep] at mem
    exact m.splice.old_mem lz old mem
  · rw [reuse_eq eq found] at mem
    have keep : (c.reuse s k x y f).path z = s.path z :=
      (State.install_old (c := c) (paths := s.armsPath f x y)
        (ret := none) (State.old_batch (c := c) (f := f) lz)).1
    rwa [keep] at mem

theorem MergeScan.fork_cross_order_left (h : c.MergeScan s k x y) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) (init : c.StageData (c.start A))
    (tr : c.Changes c.ChartSource (c.start A) m s) (found : s.fork x y = some f)
    (u : ∀ i ∈ U, i ∈ f.high) (w : ∀ j ∈ W, j ∈ (c.merge s k x y).path y) :
    Reverse.CrossOrder c (c.merge s k x y) x y U W := by
  obtain ⟨lx,ly,_⟩ := h.contacts bank
  have sides := h.step.ready.good.2.2.1.fork_sides lx ly found
  have r := (h.found bank found).1
  intro a ha b hb la lb ra rb adj
  have ka := r.known a (f.contains s (List.mem_append_left _ (u _ ha)))
  have oa := h.low_old bank ka la ra
  obtain ⟨mb,ob⟩ := h.adj_low_path bank ly oa (w _ hb) lb (rb.trans (h.contact_lt bank).le) adj
  exact h.old_contact bank ne init tr oa ob ra rb (sides.1 _ (u _ ha) _ mb) adj

theorem MergeScan.fork_cross_order_right (h : c.MergeScan s k x y) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) (init : c.StageData (c.start A))
    (tr : c.Changes c.ChartSource (c.start A) m s) (found : s.fork x y = some f)
    (u : ∀ i ∈ U, i ∈ (c.merge s k x y).path x) (w : ∀ j ∈ W, j ∈ f.low) :
    Reverse.CrossOrder c (c.merge s k x y) x y U W := by
  obtain ⟨lx,ly,_⟩ := h.contacts bank
  have sides := h.step.ready.good.2.2.1.fork_sides lx ly found
  have r := (h.found bank found).1
  intro a ha b hb la lb ra rb adj
  have kb := r.known b (f.contains s (List.mem_append_right _ (w _ hb)))
  have ob := h.low_old bank kb lb (rb.trans (h.contact_lt bank).le)
  obtain ⟨ma,oa⟩ := h.adj_low_path bank lx ob (u _ ha) la ra adj.symm
  exact h.old_contact bank ne init tr oa ob ra rb (sides.2 _ ma _ (w _ hb)) adj

theorem MergeScan.fork_cross_order (h : c.MergeScan s k x y) (bank : c.Bank)
    (ne : ∀ y ∈ c.input, c.mate y ≠ y) (init : c.StageData (c.start A))
    (tr : c.Changes c.ChartSource (c.start A) m s) (found : s.fork x y = some f)
    (u : ∀ i ∈ U, i ∈ f.high) (w : ∀ j ∈ W, j ∈ f.low) :
    Reverse.CrossOrder c (c.merge s k x y) x y U W := by
  obtain ⟨lx,ly,_⟩ := h.contacts bank
  have sides := h.step.ready.good.2.2.1.fork_sides lx ly found
  have r := (h.found bank found).1
  refine h.merge_cross_order bank ne init tr
    (fun i hi => r.known _ (f.contains s (List.mem_append_left _ (u i hi))))
    (fun j hj => r.known _ (f.contains s (List.mem_append_right _ (w j hj)))) ?_
  intro i hi j hj
  have lo := (s.fork_spec found).2.2.2.2
  exact sides.1 _ (u _ hi) _ (tail_sub (lo ▸ w _ hj))

end UMP.HI.Config
