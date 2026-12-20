import UMP.HIBlockOrder

/-! # Block order outside a registration and on fresh arm labels -/

namespace UMP.HI.Config
variable {V F : Type} {s t w : State V F} {c : Config V} {z x y u : V} {k h : ℕ}

def FloorOK (c : Config V) (t : State V F) (z : V) :=
  c.floorRank t z ≤ c.rank t (t.parent z) ∧ (t.labeled z = true → c.floorRank t z ≤ c.rank t z)

def KeepsRanks (c : Config V) (s t : State V F) :=
  ∀ x y, s.labeled x = true → s.labeled y = true →
    c.rank s x ≤ c.rank s y → c.rank t x ≤ c.rank t y

theorem blockOrder_of_known (a : Maintained t) (b : Origins t)
    (names : ∀ z, t.block (t.block z) = t.block z)
    (h : ∀ z, t.known z = true → c.FloorOK t z) : c.BlockOrder t := by
  have all (z) : c.FloorOK t z := by
    cases e : t.known z with
    | false => simp [FloorOK,floorRank,a.fixed z e,b.root z e]
    | true => exact h z e
  exact ⟨names,fun z => (all z).1,fun z => (all z).2⟩

theorem rank_lower (lim : Bounded t) (lx : t.labeled x = true) (ly : t.labeled y = true)
    (lt : c.height t x < c.height t y) : c.rank t x ≤ c.rank t y :=
  (rank_le (lim _ lx).le (lim _ ly).le).mpr (.inl lt)

variable [DecidableEq V] [Field F] [Fintype V] [DecidableEq F] {f : Fork V}

theorem Local.blockKnown (loc : c.Local s) (hz : s.known z = true) :
    s.known (s.block z) = true := by
  apply Bool.eq_true_of_not_eq_false
  intro h
  have eq := (loc.single_name h z).mp rfl
  exact Bool.noConfusion (h.symm.trans (congrArg s.known eq.symm |>.trans hz))

theorem BlockOrder.off (a : c.BlockOrder s) (loc : c.Local s) (keep : c.KeepsRanks s t)
    (hz : s.known z = true) (name : t.block z = s.block z)
    (par : t.parent z = s.parent z) (entry : t.parent (s.block z) = s.parent (s.block z))
    (prior : t.labeled z = true → s.labeled z = true) : c.FloorOK t z := by
  have root := loc.ord.pred _ (loc.blockKnown hz)
  rw [FloorOK,floorRank,name,entry,par]
  exact ⟨keep _ _ root (loc.ord.pred _ hz) (a.parent z),
    fun h => keep _ _ root (prior h) (a.label _ (prior h))⟩

theorem Route.parentLow (r : c.Route s x y f) (core : c.Core s)
    (ly : s.labeled y = true) (edge : c.model.edge s x y = true)
    (arr : arrivals s f z) : c.rank s (s.parent z) ≤ c.rank s y := by
  have le : c.rank s (s.parent x) ≤ c.rank s y :=
    core.ord.so1 _ _ (r.known _ r.left) ly (edge_iff.mp edge)
  exact (r.ancestor z arr).elim (fun h => h.trans le) id

theorem Route.above (r : c.Route s x y f) (core : c.Core s) (kh : k < h) (hh : h ≤ 2*k+1)
    (ly : s.labeled y = true) (ey : c.height s y = 2*k+1-h)
    (edge : c.model.edge s x y = true) (arr : arrivals s f z)
    (high : Path.At c.real (w.path x) h) (low : Path.At c.real (w.path y) (2*k+1-h))
    (pre : split c.real (w.path (chosen f x y z)) z (c.height s (s.parent z)))
    (path : t.path z = w.armsPath f x y z)
    (stable : c.height t (s.parent z) = c.height s (s.parent z)) :
    c.height t (s.parent z) < c.height t z := by
  have lab := core.ord.pred _ (r.known _ (f.contains s arr.1))
  have age : c.height s (s.parent z) ≤ c.height s y :=
    core.ord.monotone _ _ lab ly (r.parentLow core ly edge arr)
  obtain ⟨a,b,eq,fr,m⟩ := pre
  rw [stable]
  change c.height s (s.parent z) < Path.level c.real (t.path z)
  rw [path]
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

theorem BlockOrder.register {mask : V → Bool} {b : V} (a : c.BlockOrder s)
    (loc : c.Local s) (tab : Maintained t) (orig : Origins t)
    (reg : s.Register t k mask b) (keep : c.KeepsRanks s t)
    (copy : ∀ z, mask z = false → t.known z = s.known z ∧ t.parent z = s.parent z)
    (inside : ∀ z, mask z = true → t.known z = true → c.FloorOK t z) : c.BlockOrder t := by
  have out (z : V) (h : mask z = false) : mask (s.block z) = false :=
    (reg.whole _ _ (a.fixed z)).trans h
  apply blockOrder_of_known tab orig
  · intro z
    cases e : mask z with
    | true => rw [reg.rewrite e,reg.rewrite reg.inside]
    | false => rw [reg.stay e,reg.stay (out z e),a.fixed]
  intro z hz
  cases h : mask z with
  | true => exact inside _ h hz
  | false =>
    have old := (copy z h).1.symm.trans hz
    apply a.off loc keep old (reg.stay h) (copy _ h).2 (copy _ (out z h)).2
    exact fun l => Bool.eq_true_of_not_eq_false fun n =>
      Bool.noConfusion (l.symm.trans (reg.outside z h ⟨old,n⟩).2)

theorem BlockOrder.shared (a : c.BlockOrder s) (core : c.Core s) (p : Forest s) (old : Origins s)
    (lx : s.labeled x = true) (ly : s.labeled y = true) (found : s.fork x y = some f)
    (ins : f.inside s z = true) : c.floorRank s f.left ≤ c.floorRank s z := by
  have mono := fun u v => a.link (x := u) (y := v) old core.ord.pred
  obtain ⟨v,hv,e⟩ := List.any_eq_true.mp ins
  have same : c.floorRank s z = c.floorRank s v := by rw [floorRank,floorRank,beq_iff_eq.mp e]
  rw [same]
  obtain ⟨hi,lo⟩ := p.walks.arms p.simple lx ly found
  have ne (w : V) (h : w ∈ f.arms) : s.block f.left ≠ s.block w :=
    fun b => fork_misses found (p.simple _ lx) (p.simple _ ly) b.symm h
  have arm : v ∈ f.arms ∨ v = f.left := by
    unfold Fork.seeds at hv
    split at hv
    · exact .inl hv
    · exact (List.mem_cons.mp hv).symm
  rcases arm with h|rfl
  · rcases List.mem_append.mp h with m|m
    · exact (a.label _ (p.tracked.exits.last found)).trans
        (arm_bound mono hi m fun w hw => ne w (List.mem_append_left _ hw))
    · have eq := (s.fork_spec found).1
      have le : c.floorRank s f.left = c.floorRank s f.right := by rw [floorRank,floorRank,eq]
      rw [le]
      exact (a.label _ (p.tracked.exits.right found)).trans
        (arm_bound mono lo m fun w hw => ne w (List.mem_append_right _ hw) ∘ eq.trans)
  · exact le_rfl

end UMP.HI.Config
