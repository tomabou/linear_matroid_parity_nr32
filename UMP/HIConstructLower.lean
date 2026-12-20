import UMP.HIConstructOrder

/-!
# Grow against the current table

Construct Readout, Lower and the numerical certificate for either
outcome of the mate test. Only old-state invariants, original-line
data and availability of the next two names are used.
-/

namespace UMP.HI.Config

variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k i j : ℕ} {u y z : V} {d : Step2 V}

structure Core (c : Config V) (s : State V F) : Prop where
  good : s.vl.Good c.base
  bi : Bipartite c.base s.A
  ord : c.model.Ordered s s.A (c.tree s)
  single : ∀ x, s.known x = false → ∀ y, s.block y = s.block x → y = x
  pairs : ∀ x ∈ c.input, s.known x = false → s.labeled x = false →
    c.Virgin s x ∧ c.mate x ∈ c.input ∧ c.base (c.mate x) = c.base x ∧
    c.real x = true ∧ c.real (c.mate x) = true
  mass : ∀ x, s.labeled x = true → Path.At c.real (s.path x) (c.height s x)

structure Space (c : Config V) (s : State V F) : Prop where
  side : ∀ b, c.base (c.reserve s.used b) = b
  free : ∀ b, s.known (c.reserve s.used b) = false
  clean : ∀ b x, ¬Adj s.A (c.reserve s.used b) x
  spare : ∀ b, s.labeled (c.reserve s.used b) = false
  dummy : ∀ b, c.real (c.reserve s.used b) = false

omit [Fintype V] [DecidableEq F] in
theorem Space.old (sp : c.Space s) {mask : V → Bool}
    (hx : s.labeled z = true ∨ s.known z = true) : (c.make s u y mask).old z := by
  have ne : ∀ b, z ≠ c.reserve s.used b := by
    rintro b rfl
    simp [sp.spare,sp.free] at hx
  exact ⟨ne _,ne _⟩

theorem Core.valid (h : c.Core s) (sp : c.Space s) {mask : V → Bool}
    (root : s.labeled u = true) (arc : Adj s.A u y)
    (no : mask u = false) (yes : mask y = true) :
    (c.make s u y mask).Valid c.base s.A := by
  have old := sp.old (y := y) (mask := mask) (u := u) (.inl root)
  refine ⟨h.bi,arc,?_,?_,?_,?_,rfl,sp.side _,sp.side _,sp.clean _,sp.clean _⟩
  · simp [make] at old ⊢
    exact ⟨⟨no,old.1⟩,old.2⟩
  · simp [make,yes]
  · simp [make]
  · simp [make]

theorem Core.readout (h : c.Core s)
    (unseen : ∀ x, s.known x = true ∨ s.labeled x = true →
      t.known x = true ∨ t.labeled x = true)
    (block : ∀ x y, s.block x = s.block y → t.block x = t.block y) :
    c.model.Readout s t s.A c.base s.vl := by
  refine ⟨rfl,h.good,fun _ _ => edge_iff,h.bi,?_,?_,?_⟩
  · intro x hx
    simp [model,interface] at hx ⊢
    have n := mt (unseen x) (by simp [hx])
    simpa using n
  · intro x y hx
    simp [model,interface] at hx ⊢
    exact mt (block x y) hx
  · intro j z hz
    exact (List.getElem?_eq_some_iff.mp hz).choose

theorem Core.whole (h : c.Core s) {mask : V → Bool} (sp : c.Space s)
    (closed : ∀ x y, s.block x = s.block y → mask x = mask y)
    (x z : V) (e : s.block x = s.block z) :
    (c.make s u y mask).inside x = (c.make s u y mask).inside z := by
  have same : ∀ b, (x == c.reserve s.used b) = (z == c.reserve s.used b) := by
    intro b
    by_cases a : x = c.reserve s.used b
    · subst x
      rw [h.single _ (sp.free _) _ e.symm]
    by_cases b' : z = c.reserve s.used b
    · subst z
      rw [h.single _ (sp.free _) _ e]
    simp [a,b']
  simp only [make,closed _ _ e,same]

theorem Core.virgin (h : c.Core s) (hy : (c.model (F := F)).input j = some y)
    (un : c.model.unseen s y = true) : c.Virgin s y ∧ c.mate y ∈ c.input ∧
      c.base (c.mate y) = c.base y ∧ c.real y = true ∧ c.real (c.mate y) = true := by
  simp [model,interface] at un
  exact h.pairs y (List.mem_of_getElem? hy) un.1 un.2

theorem Core.pair_whole (h : c.Core s) (p : c.Virgin s y)
    (a b : V) (e : s.block a = s.block b) : c.pair y a = c.pair y b := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro ha
    have eq := h.single a (p.fresh a ((pair_iff (F := F)).mp ha)).1 b e.symm
    exact eq.symm ▸ ha
  · intro hb
    have eq := h.single b (p.fresh b ((pair_iff (F := F)).mp hb)).1 a e
    exact eq.symm ▸ hb

theorem Core.grow_read (h : c.Core s) (sp : c.Space s) (p : c.Virgin s y) (flag : Bool) :
    c.model.Readout s (c.discover s k u y flag) s.A c.base s.vl := by
  apply h.readout
  · intro x hx
    cases flag <;> rcases hx with a|a <;>
      simp [discover,instant,State.join,lower,State.pivot,prepare,a]
  · intro x z e
    have same := h.pair_whole p x z e
    have eq : (c.prepare s u y).block x = (c.prepare s u y).block z := by
      simp [prepare,same,e]
    cases flag
    · exact eq
    · exact State.preserved _ _ _ _ _ eq (h.whole sp (h.pair_whole p) x z e)

/-- Lower input obligations after either guard. The witness paths
can be read directly from the updated state. -/
theorem Core.lower_data (h : c.Core s) (sp : c.Space s) (flag : Bool)
    (slot : c.model.vl s k i = some u) (hy : (c.model (F := F)).input j = some y)
    (un : c.model.unseen s y = true) :
    ∃ paths, c.model.Lower s (c.discover s k u y flag) s.vl c.base c.real paths k y := by
  obtain ⟨p,found,side,orig⟩ := h.virgin hy un
  have fresh := p.fresh (c.mate y) (.inr rfl)
  obtain ⟨lab,lev⟩ := h.ord.slots k i u slot
  have before : Path.At c.real (s.path u) k := lev ▸ h.mass _ lab
  have occ : ∀ q x, x ∈ s.vl.bucket q → c.model.unseen s x = false := by
    intro q x hx
    obtain ⟨a,ha⟩ := List.mem_iff_getElem?.mp hx
    have lx : s.labeled x = true := (h.ord.slots q a x ha).1
    simp [model,interface,lx]
  have absent : c.model.unseen s (c.mate y) = true := by simp [model,interface,fresh]
  have seen : c.model.unseen (c.discover s k u y flag) y = false := by
    cases flag <;> simp [model,interface,discover,instant,State.join,lower,State.pivot,prepare,pair]
  cases flag
  · refine ⟨(c.discover s k u y false).path,absent,occ,List.mem_iff_getElem?.mp found,
      seen,side,orig,⟨s.path u,before,?_⟩,rfl⟩
    simp [model,interface,discover,lower]
  ·
    refine ⟨(c.discover s k u y true).path,absent,occ,List.mem_iff_getElem?.mp found,
      seen,side,orig,⟨_,before.tip (sp.dummy (!c.base u)) (sp.dummy (c.base u)),?_⟩,rfl⟩
    simp [model,interface,discover,instant,State.join,lower,make]

end UMP.HI.Config
