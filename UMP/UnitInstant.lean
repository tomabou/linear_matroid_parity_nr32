import UMP.UnitGrow

/-! # The immediate branch of the measured grow -/

namespace UMP.UnitSearch
open HI HI.Config

variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {c : Config V} {s : State V F} {p : Desk V} {u y : V} {k r : ℕ}

theorem grow_instant (h : Fits p c s) (bank : c.Bank) (e : Growing c s k u y)
    (both : c.model.edge s u (c.mate y) = true) (ne : c.mate y ≠ y)
    (lim : k ≤ r) (a : ℕ) :
    Correct p c s (c.discover s k u y true) k r a (grow c p k u y true) := by
  have w := e.ok.2.2.1.walks
  have loc := bank.beforeChart.table s ⟨e.ok,e.ok.2.2.1.tracked.table⟩
  have sp := bank.beforeChart.space _ e.ok
  obtain ⟨i,slot⟩ := e.slot
  obtain ⟨j,inp⟩ := e.input
  obtain ⟨v,_,_,ry,rz⟩ := loc.virgin inp e.un
  obtain ⟨lab,_⟩ := loc.ord.slots _ _ _ slot
  let z := c.mate y
  let d := c.make s u y (c.pair y)
  let q := (((p.prepare u y z).pivot d).lower (p.word u) y z true).record d.bud k
  let t := c.instant s k u y d
  have pd : c.PivotData s t k d := immediate_data loc sp v rfl lab (edge_iff.mp e.hit)
    (edge_iff.mp both)
  have info : NewTip c s t k d := by
    refine ⟨pd,.slot slot,?_,sp.spare _⟩
    intro x mx
    change (c.pair y x || x == d.bud || x == d.tip) = true at mx
    change (s.known x || c.pair y x || x == d.bud || x == d.tip) = true
    simp only [Bool.or_eq_true] at *
    tauto
  have fi : Fields q c t := by
    have g := h.toFields.pivot pd.extension.toSplice w
    have mid : Fields ((p.prepare u y z).pivot d) c ((c.prepare s u y).pivot d) := by
      refine ⟨?_,g.lit,g.dead,g.time,g.used,g.queue,g.word⟩
      have cl := (h.toFields.prepare u y).seen
      change put (p.prepare u y (c.mate y)).seen (fun _ => true) [d.bud,d.tip] =
        fun x => (c.prepare s u y).known x || x == d.bud || x == d.tip
      rw [cl]
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [put_eq]
      tauto
    have ext := pd.extension.toSplice
    have prev := Walks.nonempty w lab
    have a₁ := trail_skip prev ext.bud ext.tip
    have mass := (loc.mass _ lab).tip ext.bud ext.tip
    have lower := mid.lower (by simp) mass ry rz (v := some d.tip)
    rw [a₁,← h.word _ lab] at lower
    exact lower.register k _ _ _
  have par : Pred q t := by
    apply info.pred h.pred
    · exact Function.update_self _ _ _
    · intro x out
      have off : (c.pair y x || x == d.bud || x == d.tip) = false := out
      simp [pair] at off
      change Function.update (Function.update p.par y u) d.bud d.c x = p.par x
      simp [off]
  have carry : Carried s t [z,y] := by
    apply info.carry (a := [z]) (lev := fun x => Path.level c.real (t.path x)) rfl (by simp)
    intro x lx miss
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at miss
    simpa [t,instant,State.join,Config.lower,State.pivot,Config.prepare,
      show x ≠ c.mate y from miss.1,miss.2] using lx
  have stamp : Stamps q.age t := by
    apply carry.shift (p := p) loc.toCore pd.extension (by simp [z,ne]) rfl _ h.clock
    · intro x mx
      rcases List.mem_cons.mp mx with rfl|m
      · simp [t,instant,State.join,Config.lower,State.pivot,Config.prepare,z]
      rw [List.mem_singleton.mp m]
      simp [t,instant,State.join,Config.lower,State.pivot,Config.prepare,z,Ne.symm ne,
        List.idxOf_cons_ne _ ne]
    · change number p.age (p.time+1) [z,y] = _
      rw [h.time]
  obtain ⟨clock,change⟩ := info.front h.front
  have names : ∀ x, t.block x = if ∃ v ∈ [d.bud,d.tip,y,z], q.dir.name x = q.dir.name v then
      q.dir.name d.bud else q.dir.name x := by
    apply fuse_eq h.names pd.register (loc.fixed _ (sp.free _))
    intro x
    have a₁ := (v.fresh y (.inl rfl)).1
    have a₂ := (v.fresh z (.inr rfl)).1
    have atip : s.known d.tip = false := sp.free _
    have abud : s.known d.bud = false := sp.free _
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,List.not_mem_nil,or_false,
      loc.fixed d.bud abud,loc.single_name abud,loc.fixed y a₁,loc.fixed z a₂,loc.fixed _ atip,loc.single_name a₁,
      loc.single_name a₂,loc.single_name atip]
    change _ ↔ (c.pair y x || x == d.bud || x == d.tip) = true
    simp only [Bool.or_eq_true,pair,beq_iff_eq]
    unfold z; tauto
  obtain ⟨fit,cost⟩ := bind fi par stamp h.good clock names
  have rise : count s + 1 ≤ count t := by
    apply count_add s t [d.tip] (by simp) pd.register.keep
    intro x mx
    rw [List.mem_singleton.mp mx]
    exact ⟨info.fresh,by simp [t,instant,State.join,Config.lower,State.pivot]⟩
  dsimp only [grow]
  rw [h.make]
  refine ⟨fit,change,credit_one rise ?_⟩
  change 1400 + 160*(p.word u).line.length + (q.clear d.bud [d.bud,d.tip,y,z]).2 + 16*q.dir.bank ≤
    tariff r a + 16*(q.clear d.bud [d.bud,d.tip,y,z]).1.dir.bank
  rw [h.length loc.toCore slot,tariff]
  simp only [List.length_cons,List.length_nil] at cost
  omega

end UMP.UnitSearch
