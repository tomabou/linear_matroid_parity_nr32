import UMP.UnitPay

/-! # Growing a line, including the two endpoints of an immediate pivot -/

namespace UMP.UnitSearch
open HI HI.Config

variable {V F : Type} [DecidableEq V] {c : Config V} {s : State V F} {p : Desk V}
    {u y : V} {k i j r a : ℕ} {d : Step2 V}

def bornList (y z : V) (both : Bool) := if both then [z,y] else [z]

def Desk.lower (p : Desk V) (t : Trail V) (y z : V) (both : Bool) :=
  p.assign (bornList y z both) [z] (fun x =>
    if x = z then t.extend y z else t.extend z y)

def grow (c : Config V) (p : Desk V) (k : ℕ) (u y : V) (both : Bool) : Act V :=
  let z := c.mate y
  let t := p.word u
  let q := p.prepare u y z
  if both then
    let d := p.make c u y (c.pair y)
    let w := ((q.pivot d).lower t y z true).record d.bud k
    let b := w.clear d.bud [d.bud,d.tip,y,z]
    ⟨b.1,some (d,z),1400 + 160*t.line.length + b.2⟩
  else
    let b := (q.lower t y z false).clear y [z]
    ⟨b.1,none,800 + 80*t.line.length + b.2⟩

theorem Fields.lower (h : Fields p c s) {l : List V} {v : Option V} {m : ℕ}
    (hne : l ≠ []) (mass : Path.At c.real l m) (ry : c.real y = true)
    (rz : c.real (c.mate y) = true) :
    Fields (p.lower (trail c l) y (c.mate y) v.isSome) c (c.lower s l y v) := by
  let z := c.mate y
  let ps := fun x => if x = z then l ++ [y,z]
    else if x = y ∧ v.isSome then l ++ [z,y] else s.path x
  apply h.assign (q := ps)
  · cases v <;> simp [bornList]
  · intro x hx
    by_cases e : x = z
    · simp only [ps,e,z,ite_true]
      exact trail_extend hne ry rz mass
    have p : x = y ∧ v.isSome := by
      cases v <;> simp [bornList,e,z] at hx ⊢; grind
    simp only [ps,ite_eq_right e,ite_eq_right (show x ≠ c.mate y from e),ite_eq_left p]
    exact trail_extend hne rz ry mass
  · rfl
  · intro x
    apply Bool.eq_iff_iff.mpr
    cases v <;> simp [Config.lower,bornList,or_assoc]
  · rfl
  · cases v <;> rfl
  · rfl
  · rfl
  · intro x
    cases v <;> simp [Config.lower,ps,bornList,z] <;> grind

variable [Fintype V] [Field F] [DecidableEq F]

/-- The exact observation and both scalar tests in a successful cell. -/
structure Growing (c : Config V) (s : State V F) (k : ℕ) (u y : V) : Prop where
  ok : c.ChartSource s
  slot : ∃ i, c.model.vl s k i = some u
  input : ∃ j, (c.model (F := F)).input j = some y
  un : c.model.unseen s y = true
  hit : c.model.edge s u y = true

theorem grow_plain (h : Fits p c s) (bank : c.Bank) (e : Growing c s k u y)
    (lim : k ≤ r) (a : ℕ) :
    Correct p c s (c.discover s k u y false) k r a (grow c p k u y false) := by
  have loc := bank.beforeChart.table s ⟨e.ok,e.ok.2.2.1.tracked.table⟩
  obtain ⟨i,slot⟩ := e.slot
  obtain ⟨j,inp⟩ := e.input
  obtain ⟨v,_,_,ry,rz⟩ := loc.virgin inp e.un
  obtain ⟨lab,_⟩ := loc.ord.slots _ _ _ slot
  let z := c.mate y
  let q := (p.prepare u y z).lower (p.word u) y z false
  let t := c.lower (c.prepare s u y) (s.path u) y none
  have fi : Fields q c t := by
    simp only [q,h.word _ lab]
    exact (h.toFields.prepare u y).lower (Walks.nonempty e.ok.2.2.1.walks lab) (loc.mass _ lab) ry rz
      (v := none)
  have par : Pred q t := by
    intro x mx
    by_cases eq : x = y
    · subst x
      simp [q,Desk.lower,Desk.assign,Desk.prepare,t,Config.lower,Config.prepare,pair]
    have ez : x ≠ z := by
      intro ex
      subst x
      simp [t,Config.lower,Config.prepare,pair,z] at mx
    have prior : s.known x = false ∨ s.labeled x = false := by
      simpa [t,Config.lower,Config.prepare,pair,z,eq,show x ≠ c.mate y from ez] using mx
    change Function.update p.par y u x = if c.pair y x then u else s.parent x
    simp [pair,eq,show x ≠ c.mate y from ez,h.pred _ prior]
  have carried : Carried s t [z] := by
    apply carry (s := s) (a := [z]) (lev := fun x => Path.level c.real (t.path x))
      rfl (List.Subset.refl _)
    · intro x kx lx miss
      apply Seen.root x
      · exact (Bool.or_eq_false_iff.mp kx).1
      · have ne := fun h : x = z => miss (by simp [h])
        simpa [t,Config.lower,Config.prepare,show x ≠ c.mate y from ne] using lx
    · intro x px
      by_cases eq : c.pair y x = true
      · rw [show t.parent x = u from ite_eq_left eq]
        exact .slot slot
      have known : s.known x = true := by simpa [t,Config.lower,Config.prepare,eq] using px.1
      have un : s.labeled x = false := (Bool.or_eq_false_iff.mp
        (Bool.or_eq_false_iff.mp px.2).1).1
      rw [show t.parent x = s.parent x from ite_eq_right eq]
      exact .via _ ⟨known,un⟩
  have stamps : Stamps q.age t := by
    apply carried.copy (p := p) loc (by simp) rfl _ h.clock
    · intro x mx
      have ne : x ≠ c.mate y := fun e => mx (by simp [e,z])
      simp [t,Config.lower,Config.prepare,ne]
    · intro x mx
      rw [List.mem_singleton.mp mx]
      simp [t,Config.lower,Config.prepare,z]
    · change number p.age p.time [z] = _
      rw [h.time]
  have byName : ∀ x, t.block x =
      if ∃ a ∈ [z], q.dir.name x = q.dir.name a then q.dir.name y else q.dir.name x := by
    have ye := (v.fresh y (.inl rfl)).1
    have ze := (v.fresh z (.inr rfl)).1
    intro x
    change (if c.pair y x then y else s.block x) =
      if ∃ a ∈ [z], p.dir.name x = p.dir.name a then p.dir.name y else p.dir.name x
    simp [h.names,loc.fixed y ye,loc.fixed z ze,loc.single_name ze,pair,z]
    have fx := loc.fixed y ye
    split_ifs <;> grind
  obtain ⟨fit,cost⟩ := bind fi par stamps h.good (h.front.plain loc.toCore u v) byName
  have rise : count s + 1 ≤ count t := by
    apply count_add s t [z] (by simp)
    · intro x lx
      simp [t,Config.lower,Config.prepare,lx]
    · intro x mx
      rw [List.mem_singleton.mp mx]
      exact ⟨(v.fresh _ (.inr rfl)).2,by simp [t,Config.lower,z]⟩
  refine ⟨fit,Change.same _ rfl rfl,credit_one rise ?_⟩
  change 800 + 80*(p.word u).line.length + (q.clear y [z]).2 + 16*q.dir.bank ≤
    tariff r a + 16*(q.clear y [z]).1.dir.bank
  rw [h.length loc.toCore slot,tariff]
  simp only [List.length_singleton] at cost
  omega

end UMP.UnitSearch
