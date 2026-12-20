import UMP.HICycleOrderTrace

/-!
# Contact closure of the actual HI paths

We need a numerical consequence of HI 4.11. If a neighbor of an auxiliary
tip occurs on a search path, the tip itself occurs there. In particular
an omitted tip is silent even when its final block meets the path.

Cutting an arm at an unlabeled vertex preserves this property on the
*inclusive* suffix. The cut vertex names its block, so no block before
the cut can be met on the suffix. Keeping the cut vertex is essential
when the new upper path is formed by reversal.
-/

namespace UMP.HI.Config
open Finset
variable {V F : Type} {s t : State V F} {x y z u v g : V}
  {a b : List V} {c : Config V} {f : Fork V} {d : Step2 V} {k : ℕ}

theorem Forest.split_blocks (p : Forest s) (lx : s.labeled x = true)
    (eq : s.path x = a ++ z :: b) (un : s.labeled z = false)
    (left : u ∈ a) (right : v ∈ z :: b) : s.block u ≠ s.block v := by
  have w := p.walks.path _ lx
  have nd := p.simple _ lx
  rw [eq] at w nd
  have miss : s.block z ∉ a := by
    rw [p.tracked.names.waiting _ un]
    exact fun h => (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
  intro same
  have prior := w.prefix
  have m : s.block v ∈ a := same ▸ (prior.closed left).1
  rcases List.mem_cons.mp right with rfl|q
  · exact miss m
  · exact prior.misses (List.isChain_split.mp w.chain).2 miss _ q m

variable [Field F]

def Shields (s : State V F) (p : List V) :=
  ∀ e ∈ s.dummy, ∀ z ∈ p, Adj s.A e.1 z → e.1 ∈ p

def Shielded (s : State V F) :=
  ∀ x, s.labeled x = true → Shields s (s.path x)

theorem Shields.append (ha : Shields s a) (hb : Shields s b) : Shields s (a ++ b) := by
  intro e m z mz h
  rcases List.mem_append.mp mz with l|r
  · exact List.mem_append_left _ (ha e m _ l h)
  · exact List.mem_append_right _ (hb e m _ r h)

theorem Shields.rev (h : Shields s a) : Shields s a.reverse := by
  intro e m z mz h'
  exact List.mem_reverse.mpr (h e m z (List.mem_reverse.mp mz) h')

variable [DecidableEq V]

theorem Shielded.cut (h : Shielded s) (tips : TipPaths s) (p : Forest s)
    (lx : s.labeled x = true) (un : s.labeled z = false)
    (mem : z ∈ s.path x) : Shields s (z :: suffix (s.path x) z) := by
  obtain ⟨a,b,eq⟩ := List.append_of_mem mem
  have nd := p.simple _ lx
  have old := h x lx
  rw [eq] at nd old ⊢
  rw [suffix_of_simple nd]
  intro e m v hv adj
  have all := old _ m _ (List.mem_append_right _ hv) adj
  exact (List.mem_append.mp all).resolve_left fun left =>
    p.split_blocks lx eq un left hv ((tips e m).2.1 v adj)

theorem Shielded.arm (h : Shielded s) (tips : TipPaths s) (p : Forest s)
    (r : c.Route s x y f) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (n : arrivals s f z) : Shields s (z :: suffix (s.path (chosen f x y z)) z) := by
  obtain ⟨a,b,eq,_⟩ := r.decomposition _ n
  exact h.cut tips p (by unfold chosen; split <;> assumption) n.2 (by rw [eq]; simp)

theorem Shielded.reuse (h : Shielded s) (tips : TipPaths s) (p : Forest s)
    (r : c.Route s x y f) (lx : s.labeled x = true) (ly : s.labeled y = true)
    [Fintype V] : Shielded (c.reuse s k x y f) := by
  intro z l
  change (s.labeled z || (s.batch c f).contains z) = true at l
  change Shields s (if z ∈ s.batch c f then s.armsPath f x y z else s.path z)
  split
  · next m =>
    have tail := (h.arm tips p r lx ly (State.batch_mem.mp m)).rev
    simp only [List.reverse_cons,chosen] at tail
    unfold State.armsPath Path.upper Path.turn
    split
    · next b => rw [ite_eq_left b] at tail; rw [List.append_assoc]; exact (h _ ly).append tail
    · next b => rw [ite_eq_right b] at tail; rw [List.append_assoc]; exact (h _ lx).append tail
  · next m => exact h z (by simpa [m] using l)


theorem Shields.pivot (h : Shields s a) (tips : TipPaths s)
    (sp : c.Splice s d) (valid : d.Valid c.base s.A)
    (whole : ∀ x y, s.block x = s.block y → d.inside x = d.inside y)
    (sub : a ⊆ b) (back : ∀ z ∈ b, d.old z → z ∈ a)
    (fresh : ∀ z ∈ b, d.inside z = true → d.tip ∈ b) : Shields (s.pivot d) b := by
  intro e me z mz adj
  rcases mem_insert.mp me with rfl|old
  · exact fresh z mz (Bool.eq_true_of_not_eq_false fun no => valid.no_tip no adj)
  obtain ⟨l,sealed,_⟩ := tips _ old
  have prior : Adj s.A e.1 z := (valid.unchanged (sp.fresh _ l)
    (fun u n => whole _ _ (sealed _ n))).mp adj
  exact sub (h e old z (back _ mz (valid.old_of_adj prior.symm)) prior)

theorem Shielded.lift (h : Shielded s) (tips : TipPaths s)
    (sp : c.Splice s d) (valid : d.Valid c.base s.A)
    (whole : ∀ x y, s.block x = s.block y → d.inside x = d.inside y) :
    Shielded (s.pivot d) := by
  intro x l
  change (s.labeled x || x == d.tip) = true at l
  change Shields (s.pivot d) (s.liftPath d x)
  by_cases eq : x = d.tip
  · rw [State.liftPath,ite_eq_left eq]
    apply (h _ sp.anchor).pivot tips sp valid whole (fun _ m => List.mem_append_left _ m)
    · intro z mz old
      simpa [old.1,old.2] using mz
    · simp
  have lx : s.labeled x = true := by simpa [eq] using l
  apply (h x lx).pivot tips sp valid whole (sp.keeps_path lx)
  · intro z mz old
    simp only [State.liftPath,ite_eq_right eq] at mz
    split at mz
    · next met =>
      rw [sp.meet _ lx met]
      simpa [Path.splice,old.1,old.2] using mz
    · exact mz
  · intro z mz inside
    simp only [State.liftPath,ite_eq_right eq] at mz ⊢
    split
    · simp [Path.splice]
    · next neg => rw [ite_eq_right neg] at mz; exact (neg (List.any_eq_true.mpr ⟨_,mz,inside⟩)).elim

theorem Shielded.lower (h : Shielded s) {o : Option V}
    (left : Shields s (a ++ [y,c.mate y]))
    (right : o.isSome → Shields s (a ++ [c.mate y,y])) :
    Shielded (c.lower s a y o) := by
  intro x hx
  change (s.labeled x || x == c.mate y || (x == y && o.isSome)) = true at hx
  change Shields s (if x = c.mate y then _ else if x = y ∧ o.isSome then _ else _)
  split
  · exact left
  · next ne =>
    split
    · next e => exact right e.2
    · next no =>
      simp [ne] at hx
      exact h x (hx.resolve_right no)

variable [Fintype V] [DecidableEq F]
theorem virgin_shield (tips : TipPaths s) (seen : Tied s) (line : c.Virgin s y) :
    Shields s [y,c.mate y] := by
  intro e m z hz adj
  have known : s.labeled z = true ∨ s.known z = true := by
    by_cases eq : z = e.2
    · exact .inr (eq.symm ▸ (seen e m).2.2)
    exact .inl ((tips _ m).2.2 z adj eq).1
  obtain ⟨a,b⟩ := line.away known
  simp [a,b] at hz


theorem Shielded.discover (h : Shielded s) (tips : TipPaths s) (seen : Tied s)
    (loc : c.Local s) (sp : c.Space s) (line : c.Virgin s y) (lab : s.labeled u = true)
    (edge : c.model.edge s u y = true) :
    Shielded (c.discover s k u y (c.model.edge s u (c.mate y))) := by
  have virgin := virgin_shield tips seen line
  cases flag : c.model.edge s u (c.mate y) with
  | false =>
    exact Shielded.lower (s := c.prepare s u y) (c := c) (a := s.path u) (y := y) (o := none)
      h ((h u lab).append virgin) (by simp)
  | true =>
    let d := c.make s u y (c.pair y)
    let t := c.instant s k u y d
    have data : c.PivotData s t k d :=
      immediate_data loc sp line rfl lab (edge_iff.mp edge) (edge_iff.mp flag)
    have whole := data.register.whole
    have step := data.extension.toSplice
    have lifted := h.lift tips step data.valid whole
    have extend (q : List V) (hq : Shields s q) :
        Shields (s.pivot d) (s.path u ++ [d.bud,d.tip] ++ q) := by
      apply ((h u lab).append hq).pivot tips step data.valid whole
      · intro z mz
        simp only [List.mem_append] at mz ⊢
        tauto
      · intro z mz old
        simpa [old.1,old.2] using mz
      · simp
    exact Shielded.lower (s := (c.prepare s u y).pivot d) (c := c)
      (a := s.path u ++ [d.bud,d.tip]) (y := y) (o := some d.tip)
      lifted (extend _ virgin) (fun _ => extend _ virgin.rev)


theorem Shielded.insert (h : Shielded s) (tips : TipPaths s) (p : Forest s)
    (loc : c.Local s) (sp : c.Space s) (r : c.Route s x y f)
    (m : c.NewArm s f g) {i j : ℕ} (high : c.model.vl s j i = some x)
    (ly : s.labeled y = true) (e : c.model.edge s x y = true) :
    Shielded (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let w := s.pivot d
  have lx : s.labeled x = true := (loc.ord.slots _ _ _ high).1
  have valid := m.valid loc.toCore sp
  have whole := (m.register (k := k) loc sp r).whole
  have lifted : Shielded w := h.lift tips m.splice valid whole
  have top : d.tip ∈ w.path x := lift_tip (m.inside r.left) (p.walks.last lx)
  have bot : d.tip ∈ w.path y := lift_tip (m.inside (f.contains s
    (List.mem_append_right _ (m.low loc.toCore r high e)))) (p.walks.last ly)
  intro z l
  change (w.labeled z || (w.batch c f).contains z) = true at l
  change Shields w (if z ∈ w.batch c f then w.armsPath f x y z else w.path z)
  split
  · next mz =>
    obtain ⟨arm,un⟩ := State.batch_mem.mp mz
    have n : arrivals s f z := ⟨arm,(Bool.or_eq_false_iff.mp un).1⟩
    have lz : s.labeled (chosen f x y z) = true := by unfold chosen; split <;> assumption
    have tail := (h.arm tips p r lx ly n).rev
    let q := (z :: suffix (s.path (chosen f x y z)) z).reverse
    have extend (u) (lu : s.labeled u = true) (tip : d.tip ∈ w.path u) :
        Shields w (w.path u ++ q) := by
      intro a ma v mv adj
      rcases List.mem_append.mp mv with left|right
      · have prev : w.labeled u = true := by simp [w,State.pivot,lu]
        exact List.mem_append_left _ (lifted u prev a ma v left adj)
      rcases mem_insert.mp ma with rfl|old
      · exact List.mem_append_left _ tip
      obtain ⟨le,sealed,_⟩ := tips _ old
      have prior := (valid.unchanged (m.splice.fresh _ le)
        (fun u m => whole _ _ (sealed _ m))).mp adj
      exact List.mem_append_right _ (tail a old v right prior)
    have tx : Shields w (w.path x ++ q) := extend x lx top
    have ty : Shields w (w.path y ++ q) := extend y ly bot
    have same : suffix (w.path (chosen f x y z)) z = suffix (s.path (chosen f x y z)) z :=
      m.tail sp r n lz
    simp only [q,← same] at tx ty
    simp only [List.reverse_cons,chosen] at tx ty
    unfold State.armsPath Path.upper Path.turn
    simp only [List.append_assoc]
    split
    · next b => rw [ite_eq_left b] at ty; exact ty
    · next b => rw [ite_eq_right b] at tx; exact tx
  · next no => exact lifted z (by simpa [no] using l)

theorem Shielded.step (h : Shielded s) (tips : TipPaths s) (seen : Tied s)
    (pre : c.BeforeStep (F := F) c.ChartSource)
    (step : c.model.Mutation c.ChartSource s k t) : Shielded t := by
  have good := step.ready.good
  have p := good.2.2.1
  have loc := pre.table s ⟨good,p.tracked.table⟩
  have sp := pre.space s good
  cases step with
  | grow _ _ _ slot inp un edge =>
    exact h.discover tips seen loc sp (loc.virgin inp un).1 (loc.ord.slots _ _ _ slot).1 edge
  | @blossom j i b x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    have lx : s.labeled x = true := (loc.ord.slots _ _ _ high).1
    have ly : s.labeled y = true := (loc.ord.slots _ _ _ low).1
    change Shielded (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      exact h.insert tips p loc sp r m high ly edge
    · rw [reuse_eq eq found]
      exact h.reuse tips p r lx ly

theorem Shielded.trace (bank : c.Bank) {A : V → V → F} {m : ℕ}
    (tr : c.Changes c.ChartSource (c.start A) m s) : Shielded s := by
  induction tr with
  | refl => simp [Shielded,Shields,Config.start]
  | next tr step ih =>
    exact ih.step (TipPaths.trace bank tr) (Untied.trace bank tr).2 bank.beforeChart step

end UMP.HI.Config
