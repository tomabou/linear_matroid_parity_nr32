import UMP.HIArmPartsParent

/-!
# Preserve a separator condition born before contraction

The comparison is relative to the *current* parent of the separator.
When the common parent moves, the new tip reads the old zero. A strict
comparison cannot turn into equality. No use of SO2 inside a block.
-/

namespace UMP.HI.Config
open Reverse Finset

variable {V F : Type} [DecidableEq V] [Field F]
    {c : Config V} {s t : State V F} {a x y z v g u : V} {f : Fork V}
    {k : ℕ} {d : Step2 V} {U : Finset V}

structure ArmStep (c : Config V) (s t : State V F) : Prop where
  labeled : ∀ v, s.labeled v = true → t.labeled v = true
  known : ∀ v, s.known v = true → t.known v = true
  live : ∀ v, s.labeled v = true → t.retired v = s.retired v
  frag : ∀ v, s.labeled v = true → t.frag v = s.frag v
  coeff : ∀ u v, s.labeled u = true → s.labeled v = true → t.A u v = s.A u v
  block : ∀ u v, s.block u = s.block v → t.block u = t.block v
  keep : c.KeepsRanks s t
  edge : ∀ a, s.known a = true → Adj s.A a (s.parent a) → Adj t.A a (t.parent a)
  fixed : ∀ a, s.known a = true → s.labeled a = true → Adj s.A a (s.parent a) →
    t.parent a = s.parent a
  before : ∀ a v, s.known a = true → s.labeled v = true →
    c.rank s (s.parent a) < c.rank s v →
    c.rank t (t.parent a) ≤ c.rank t v ∧ t.parent a ≠ v
  carry : ∀ a v, s.known a = true → s.known v = true → s.labeled v = true →
    s.block a = s.block v →
    c.rank s (s.parent a) ≤ c.rank s (s.parent v) →
    (s.parent v = s.parent a → ¬Adj s.A (s.parent a) v) →
    c.rank t (t.parent a) ≤ c.rank t (t.parent v) ∧
      (t.parent v = t.parent a → ¬Adj t.A (t.parent a) v)

variable [Fintype V] [DecidableEq F]

theorem ArmStep.still (core : c.Core s)
    (l : ∀ v, s.labeled v = true → t.labeled v = true)
    (kn : ∀ v, s.known v = true → t.known v = true)
    (live : ∀ v, s.labeled v = true → t.retired v = s.retired v)
    (fr : ∀ v, s.labeled v = true → t.frag v = s.frag v)
    (A : ∀ u v, s.known u = true ∨ s.labeled u = true → s.known v = true ∨ s.labeled v = true → t.A u v = s.A u v)
    (bl : ∀ u v, s.block u = s.block v → t.block u = t.block v)
    (keep : c.KeepsRanks s t)
    (par : ∀ v, s.known v = true → t.parent v = s.parent v) :
    c.ArmStep s t := by
  have B : ∀ u v, s.labeled u = true → s.labeled v = true → t.A u v = s.A u v :=
    fun _ _ h g => A _ _ (.inr h) (.inr g)
  refine ⟨l,kn,live,fr,B,bl,keep,?_,fun _ h _ _ => par _ h,?_,?_⟩
  · intro a ka adj
    have lp : s.labeled (s.parent a) = true := core.ord.pred _ ka
    rw [par a ka,Adj,A _ _ (.inl ka) (.inr lp),A _ _ (.inr lp) (.inl ka)]
    exact adj
  · intro a v ka lv lt
    rw [par _ ka]
    exact ⟨keep _ _ (core.ord.pred _ ka) lv lt.le,fun e => lt.ne (congrArg (c.rank s) e)⟩
  · intro a v ka kv lv _ le no
    have lp : s.labeled (s.parent a) = true := core.ord.pred _ ka
    rw [par _ ka,par _ kv,Adj,B _ _ lp lv,B _ _ lv lp]
    exact ⟨keep _ _ lp (core.ord.pred _ kv) le,no⟩

theorem ArmStep.plain (loc : c.Local s) (sp : c.Space s)
    (p : c.Virgin s y) (l : s.labeled u = true) :
    c.ArmStep s (c.discover s k u y false) := by
  apply still (t := c.discover s k u y false) loc.toCore _ _ (fun _ _ => rfl) _ (fun _ _ _ _ => rfl)
    (read_preserves (loc.grow_read sp p false)) (p.plain loc.budget l).keep
  · intro z kz
    obtain ⟨a,b⟩ := p.away (.inr kz)
    simp [discover,lower,prepare,pair,a,b]
  · intro z lz
    simp [discover,lower,prepare,lz]
  · intro z kz
    simp [discover,lower,prepare,kz]
  · intro z lz
    simp [discover,lower,prepare,(p.away (.inl lz)).2]

theorem ArmStep.instant (loc : c.Local s) (sp : c.Space s)
    (p : c.Virgin s y) (l : s.labeled u = true) (hit : Adj s.A u y)
    (both : Adj s.A u (c.mate y)) : c.ArmStep s (c.discover s k u y true) := by
  let d := c.make s u y (c.pair y)
  let t := c.instant s k u y d
  have data : c.PivotData s t k d := immediate_data loc sp p rfl l hit both
  have out (z : V) (hz : s.labeled z = true ∨ s.known z = true) :
      d.old z ∧ d.inside z = false := by
    obtain ⟨a,b⟩ := p.away hz
    have oz : d.old z := sp.old hz
    exact ⟨oz,(make_old oz).trans (by simp [pair,a,b])⟩
  apply still loc.toCore _ _ _ _ _ (read_preserves (loc.grow_read sp p true))
    data.extension.keep
  · intro z kz
    obtain ⟨a,b⟩ := p.away (.inr kz)
    obtain ⟨oz,outside⟩ := out z (.inr kz)
    change (c.prepare s u y).redirect d z = _
    simp [State.redirect,oz.1,oz.2,outside,prepare,pair,a,b]
  · intro z lz
    change (s.labeled z || z == d.tip || z == c.mate y || (z == y && true)) = true
    simp [lz]
  · intro z kz
    change (s.known z || c.pair y z || z == d.bud || z == d.tip) = true
    simp [kz]
  · intro z lz
    change (s.retired z || z == y) = _
    simp [(p.away (.inl lz)).1]
  · intro z lz
    obtain ⟨a,b⟩ := p.away (.inl lz)
    have ot := (out z (.inl lz)).1.2
    change t.frag z = _
    simp [t,Config.instant,State.join,lower,State.pivot,prepare,a,b,ot]
  · intro i j li lj
    obtain ⟨oi,mi⟩ := out i li.symm
    obtain ⟨oj,mj⟩ := out j lj.symm
    exact Step2.same oi oj (mi.trans mj.symm)

theorem ArmStep.reuse (loc : c.Local s) (q : Forest (c.reuse s k x y f)) :
    c.ArmStep s (c.reuse s k x y f) := by
  let t := c.reuse s k x y f
  have stable (v : V) (lv : s.labeled v = true) :
      c.height t v = c.height s v ∧ t.pos v = s.pos v ∧ t.labeled v = true := by
    obtain ⟨path,pos⟩ := State.install_old (c := c) (paths := s.armsPath f x y)
      (ret := none) (State.old_batch (c := c) (f := f) lv)
    refine ⟨congrArg (Path.level c.real) path,pos,?_⟩
    change (s.labeled v || _) = true
    simp [lv]
  apply still (t := c.reuse s k x y f) loc.toCore (fun _ l => (stable _ l).2.2) (fun _ e => e)
    (fun _ _ => rfl) _ (fun _ _ _ _ => rfl) _ _ (fun _ _ => rfl)
  · intro z lz
    change (if z ∈ s.batch c f then _ else s.frag z) = _
    rw [ite_eq_right (State.old_batch lz)]
  · intro u v eq
    simp only [Config.reuse,State.join,State.install,f.whole s eq,eq]
  · intro u v lu lv le
    have bound := q.tracked.table.budget
    rw [rank_le (bound _ (stable u lu).2.2).le (bound _ (stable v lv).2.2).le,
      (stable u lu).1,(stable v lv).1,(stable u lu).2.1,(stable v lv).2.1]
    exact (rank_le (loc.budget _ lu).le (loc.budget _ lv).le).mp le

theorem ArmStep.insert (loc : c.Local s) (sp : c.Space s) (r : c.Route s x y f)
    (m : c.NewArm s f g) : c.ArmStep s (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let t := c.insertArm s k x y f d
  let w := s.pivot d
  have ext : c.Extension s t d := m.splice.extend
  have valid : d.Valid c.base s.A := m.valid loc.toCore sp
  have reg : s.Register t k d.inside d.bud := m.register loc sp r
  have old (z : V) (kz : s.known z = true) : d.old z := sp.old (.inr kz)
  have unmoved (z : V) (lz : s.labeled z = true) (inside : d.inside z = true)
      (adj : Adj s.A z d.c) : False :=
    (loc.ord.child m.branch (ext.fresh _ lz) inside adj).2.2 lz
  have coeff (i j : V) (li : s.labeled i = true) (lj : s.labeled j = true) :
      t.A i j = s.A i j := by
    by_contra h
    rcases Step2.changed (ext.fresh _ li) (ext.fresh _ lj) h with cause|cause
    · exact unmoved i li cause.1 cause.2.2.1
    · exact unmoved j lj cause.1 cause.2.2.1
  have par (z : V) (kz : s.known z = true) :
      t.parent z = if d.inside z = true ∧ s.parent z = d.c then d.tip else s.parent z := by
    change s.redirect d z = _
    simp [State.redirect,(old _ kz).1,(old _ kz).2]
  refine ⟨?_,?_,?_,?_,coeff,read_preserves (loc.insert_read sp g),ext.keep,?_,?_,?_,?_⟩
  · exact reg.keep
  · intro z kz
    change (s.known z || z == d.bud || z == d.tip) = true
    simp [kz]
  · intro z lz
    have miss : z ≠ d.g := fun e => unmoved z lz (e.symm ▸ valid.gone)
      (by rw [e]; exact valid.arc.symm)
    change (s.retired z || z == d.g) = _
    simp [miss]
  · intro z lz
    have lab : w.labeled z = true := by simp [w,State.pivot,lz]
    change (if z ∈ w.batch c f then _ else w.frag z) = _
    rw [ite_eq_right (State.old_batch lab)]
    exact ite_eq_right (ext.fresh _ lz).2
  · intro a ka adj
    have lp : s.labeled (s.parent a) = true := loc.ord.pred _ ka
    rw [par a ka]
    split
    · next h =>
      exact ((valid.tip (old _ ka)).mpr ⟨h.1,by rw [← h.2]; exact adj.symm⟩).symm
    · next h =>
      by_contra absent
      rcases Step2.removed adj absent valid with cause|cause
      · exact h ⟨cause.1,(loc.ord.child m.branch (old _ ka) cause.1 cause.2.2.1).1⟩
      · exact unmoved _ lp cause.1 cause.2.2.1
  · intro a ka la adj
    rw [par a ka,ite_eq_right]
    rintro ⟨inside,eq⟩
    exact unmoved a la inside (eq ▸ adj)
  · intro a v ka lv lt
    rw [par a ka]
    split
    · next h => exact ⟨ext.next _ lv (h.2 ▸ lt),(ext.fresh _ lv).2.symm⟩
    · exact ⟨ext.keep _ _ (loc.ord.pred _ ka) lv lt.le,fun e => lt.ne (congrArg (c.rank s) e)⟩
  · intro a v ka kv lv bl le no
    have la : s.labeled (s.parent a) = true := loc.ord.pred _ ka
    have lp : s.labeled (s.parent v) = true := loc.ord.pred _ kv
    have inside : d.inside a = d.inside v := reg.whole _ _ bl
    rw [par _ ka,par _ kv,inside]
    split
    · next ha =>
      split
      · next hv =>
        refine ⟨le_rfl,fun _ e => ?_⟩
        have bad := ((valid.tip (ext.fresh _ lv)).mp e).2
        exact no (hv.2.trans ha.2.symm) (by rw [ha.2]; exact bad)
      · next hv =>
        have lt : c.rank s (s.parent a) < c.rank s (s.parent v) :=
          lt_of_le_of_ne le fun h => hv ⟨ha.1,(loc.ord.unique _ _ lp la h.symm).trans ha.2⟩
        exact ⟨ext.next _ lp (ha.2 ▸ lt),fun e => ((ext.fresh _ lp).2 e).elim⟩
    · split
      · next hv =>
        have hi := ext.keep _ _ la lp le
        rw [hv.2] at hi
        exact ⟨hi.trans ext.after,fun e => ((ext.fresh _ la).2 e.symm).elim⟩
      · refine ⟨ext.keep _ _ la lp le,fun eq e => no eq ?_⟩
        rw [Adj,coeff _ _ la lv,coeff _ _ lv la] at e
        exact e

theorem ArmStep.mutation (bank : c.Bank) (ne : ∀ y ∈ c.input, c.mate y ≠ y)
    (step : c.model.Mutation c.ChartSource s k t) : c.ArmStep s t := by
  have pre := bank.beforeChart (F := F)
  have good := step.ready.good
  have p := good.2.2.1
  have loc := pre.table s ⟨good,p.tracked.table⟩
  have sp := pre.space s good
  have q := pre.forest ne step p
  cases step with
  | @grow i j u v scan _ _ slot inp un hit =>
    have line := (loc.virgin inp un).1
    have lab := (loc.ord.slots _ _ _ slot).1
    change c.ArmStep s (c.discover s k u v (c.model.edge s u (c.mate v)))
    cases flag : c.model.edge s u (c.mate v) with
    | false => exact plain loc sp line lab
    | true => exact instant loc sp line lab (edge_iff.mp hit) (edge_iff.mp flag)
  | @blossom j i b x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    change Forest (c.merge s k x y) at q
    change c.ArmStep s (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      exact insert loc sp r m
    · rw [reuse_eq eq found] at q ⊢
      exact reuse loc q

end UMP.HI.Config
