import UMP.UnitDesk

/-!
# Transporting the direct-address columns through a registration

Old preorders survive both a shift and an append. Newly pending
vertices point back to a name whose age was already observed.
-/

namespace UMP.UnitSearch
open HI HI.Config UnitClasses

variable {V F : Type} {s t : State V F} {c : Config V} {p q : Desk V}
    {l a : List V} {lev : V → ℕ} {b x y : V} {d : Step2 V} {k : ℕ}

structure Carried (s t : State V F) (l : List V) : Prop where
  old : ∀ z, Seen t z → z ∉ l → Seen s z

theorem carry (vl : t.vl = s.vl.push a lev) (sub : a ⊆ l)
    (back : ∀ z, t.known z = false → t.labeled z = true → z ∉ l → Seen s z)
    (via : ∀ z, Pending t z → Seen s (t.parent z)) :
    Carried s t l := by
  constructor
  intro z h miss
  cases h with
  | root _ u v => exact back _ u v miss
  | via u a => exact via _ a
  | slot r =>
    rw [vl] at r
    exact .slot ((VL.origin r).resolve_right fun e => miss (sub e.2.1))

variable [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]

theorem Carried.copy (r : Carried s t l) (a : c.Local s) (nd : l.Nodup)
    (len : t.bound = s.bound + l.length) (age : q.age = number p.age s.bound l)
    (h : Stamps p.age s) (old : ∀ z, z ∉ l → t.pos z = s.pos z)
    (new : ∀ z ∈ l, t.pos z = s.bound + l.idxOf z) : Stamps q.age t := by
  rw [age]
  apply h.next nd le_rfl len new
  · intro z e m
    have prev := r.old z e m
    exact ⟨prev,(old _ m).symm ▸ a.budget _ (prev.label a.toCore)⟩
  · intro i j _ _ mi mj
    rw [old _ mi,old _ mj]

theorem Carried.shift (r : Carried s t l) (a : c.Core s) (ext : c.Extension s t d)
    (nd : l.Nodup) (len : t.bound = s.bound + 1 + l.length)
    (age : q.age = number p.age (s.bound+1) l)
    (h : Stamps p.age s) (new : ∀ z ∈ l, t.pos z = s.bound + 1 + l.idxOf z) :
    Stamps q.age t := by
  rw [age]
  apply h.next nd (Nat.le_succ _) len new
  · intro z e m
    have prev := r.old z e m
    have lz := prev.label a
    have lim := ext.budget z lz
    refine ⟨prev,?_⟩
    rw [ext.pos _ (.inl lz),State.shift,ite_eq_right (ext.fresh _ lz).2]
    split <;> omega
  · intro i j si sj mi mj
    have li := (r.old i si mi).label a
    have lj := (r.old j sj mj).label a
    simp only [ext.pos _ (.inl li),ext.pos _ (.inl lj),State.shift,
      ite_eq_right (ext.fresh _ li).2,ite_eq_right (ext.fresh _ lj).2]
    split_ifs <;> omega

/-- Slot and rank data for both kinds of insertion. -/
structure NewTip (c : Config V) (s t : State V F) (k : ℕ) (d : Step2 V) : Prop where
  data : c.PivotData s t k d
  anchor : Seen s d.c
  known : ∀ z, d.inside z = true → t.known z = true
  fresh : s.labeled d.tip = false

omit [DecidableEq F] in
theorem NewTip.carry (h : NewTip c s t k d) (vl : t.vl = s.vl.push a lev)
    (sub : a ⊆ l) (old : ∀ z, t.labeled z = true → z ∉ l → s.labeled z = true ∨ z = d.tip) :
    Carried s t l := by
  apply UnitSearch.carry vl sub
  · intro z unknown lz miss
    have no : z ≠ d.tip := by
      rintro rfl
      exact Bool.noConfusion (unknown.symm.trans (h.known _ h.data.valid.t))
    exact .root z (Bool.eq_false_iff.mpr fun kz =>
      Bool.noConfusion (unknown.symm.trans (h.data.known _ kz))) ((old _ lz miss).resolve_right no)
  · intro z pz
    cases e : d.inside z with
    | true =>
      have eq : z = d.bud := Classical.byContradiction fun ne =>
        Bool.noConfusion (pz.2.symm.trans (h.data.register.assign z e ne))
      rw [eq,h.data.first]
      exact h.anchor
    | false =>
      obtain ⟨known,parent⟩ := h.data.external _ e
      rw [parent]
      exact .via z ⟨known.symm.trans pz.1,Bool.eq_false_iff.mpr fun l =>
        Bool.noConfusion (pz.2.symm.trans (h.data.register.keep _ l))⟩

omit [DecidableEq F] in
theorem NewTip.pred (h : NewTip c s t k d) (r : Pred p s)
    (bud : q.par d.bud = d.c) (out : ∀ z, d.inside z = false → q.par z = p.par z) :
    Pred q t := by
  intro z m
  by_cases e : z = d.bud
  · rw [e,bud,h.data.first]
  have miss : d.inside z = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    simp [h.known _ hit,h.data.register.assign _ hit e] at m
  obtain ⟨known,parent⟩ := h.data.external _ miss
  have prior : s.known z = false ∨ s.labeled z = false :=
    m.imp (fun a => known.symm.trans a) fun a => Bool.eq_false_iff.mpr fun l =>
      Bool.noConfusion (a.symm.trans (h.data.register.keep _ l))
  rw [out _ miss,r _ prior,parent]

omit [DecidableEq F] in
theorem NewTip.front (h : NewTip c s t k d) (fr : Front p.born s) :
    Front (Function.update p.born d.bud (some k)) t ∧ Change s t k := by
  apply fr.register h.data.register h.data.known
  have ne : d.tip ≠ d.bud := by
    intro e
    have f := h.data.valid.sideT
    rw [e,h.data.valid.sideB] at f
    simp at f
  exact ⟨_,State.in_cut.mpr ⟨h.data.valid.t,ne⟩,h.fresh⟩

omit [Field F] [DecidableEq F] in
theorem bind (fields : Fields q c t) (par : Pred q t) (st : Stamps q.age t)
    (old : q.dir.Good) (clock : Front q.born t)
    (names : ∀ z, t.block z = if ∃ a ∈ l, q.dir.name z = q.dir.name a then
        q.dir.name b else q.dir.name z) :
    Fits (q.clear b l).1 c t ∧
      (q.clear b l).2 + 16*q.dir.bank ≤ 1 + 28*l.length + 16*(q.clear b l).1.dir.bank := by
  obtain ⟨good,cost,eq⟩ := old.fuse b l
  refine ⟨⟨⟨fields.seen,fields.lit,fields.dead,fields.time,fields.used,fields.queue,fields.word⟩,
    par,st,good,?_,clock⟩,cost⟩
  exact funext fun z => (eq z).trans (names z).symm

omit [Field F] [DecidableEq F] in
theorem fuse_eq {m : V → Bool} (names : q.dir.name = s.block)
    (r : s.Register t k m b) (fix : s.block b = b)
    (mask : ∀ z, (∃ a ∈ l, s.block z = s.block a) ↔ m z = true) (z : V) :
    t.block z = if ∃ a ∈ l, q.dir.name z = q.dir.name a then q.dir.name b else q.dir.name z := by
  simp only [names,r.block,fix,mask]

end UMP.UnitSearch
