import UMP.HIPivotVL

/-!
# From the two path assignments to verified label buckets

Grow appends the lower end of a newly found original line. The
ordinary merger appends the active upper vertices on the two arms.
Here level, append order, previous-slot provenance, width and parity
are all consequences of the concrete lists and paths.
-/

namespace UMP.HI.Model

variable {S V F : Type} [Field F] {m : Model S V} {s t : S} {base : V → Bool}
  {A : V → V → F} {new : V → Prop} {xs : List V} {v : VL V}
  {real : V → Bool} {paths : V → List V} {k h i j : ℕ} {x y : V} {o : Tree V}

def line (m : Model S V) (y x : V) := x = y ∨ x = m.mate y

/-- Data shared by the two updates. -/
structure Readout (m : Model S V) (s t : S) (A : V → V → F) (base : V → Bool) (v : VL V) :
    Prop where
  read : m.vl s = v.read
  good : v.Good base
  old : ∀ x y, m.edge s x y = true ↔ Adj A x y
  bi : Bipartite base A
  unseen : ∀ y, m.unseen t y = true → m.unseen s y = true
  apart : ∀ x y, m.separate t x y = true → m.separate s x y = true
  input : ∀ j y, m.input j = some y → j < m.inputs

/-- Algorithm 5. The path to the predecessor can already include
a dummy at its end, by Path.At.tip. -/
structure Lower (m : Model S V) (s t : S) (v : VL V) (base real : V → Bool)
    (paths : V → List V) (k : ℕ) (y : V) : Prop where
  unseen : m.unseen s (m.mate y) = true
  occupied : ∀ p x, x ∈ v.bucket p → m.unseen s x = false
  found : ∃ b, m.input b = some (m.mate y)
  seen : m.unseen t y = false
  pair : base (m.mate y) = base y
  orig : real y = true ∧ real (m.mate y) = true
  path : ∃ p, Path.At real p k ∧ paths (m.mate y) = p ++ [y,m.mate y]
  after : m.vl t = (v.assign [m.mate y] real paths).read

theorem Lower.append (r : m.Readout s t A base v) (u : m.Lower s t v base real paths k y)
    (uy : m.unseen s y = true) :
    m.Append s t (m.line y) v [m.mate y] (fun z => Path.level real (paths z)) := by
  refine ⟨r.read,u.after,?_,?_⟩
  · rintro p x hx (rfl | rfl)
    · exact Bool.noConfusion ((u.occupied p _ hx).symm.trans uy)
    · exact Bool.noConfusion ((u.occupied p _ hx).symm.trans u.unseen)
  · intro z hz
    exact Or.inr (List.mem_singleton.mp hz)

theorem Lower.level (u : m.Lower s t v base real paths k y) :
    Path.level real (paths (m.mate y)) = k+1 := by
  obtain ⟨p,a,b⟩ := u.path
  rw [b]
  exact (a.lower u.orig.1 u.orig.2).level

theorem Lower.side (r : m.Readout s t A base v) (u : m.Lower s t v base real paths k y)
    (slot : m.vl s k i = some x) (edge : m.edge s x y = true) :
    base (m.mate y) = true ↔ Path.level real (paths (m.mate y)) % 2 = 0 := by
  rw [u.pair,u.level]
  rw [r.read] at slot
  have ne := r.bi.flip ((r.old x y).mp edge)
  have a := r.good.side _ _ (VL.member slot)
  cases ex : base x <;> cases ey : base y <;> simp [ex,ey] at ne a ⊢ <;> omega

theorem Lower.good (r : m.Readout s t A base v) (u : m.Lower s t v base real paths k y)
    (slot : m.vl s k i = some x) (uy : m.unseen s y = true) (edge : m.edge s x y = true) :
    (v.assign [m.mate y] real paths).Good base := by
  apply (u.append r uy).good r.good (by simp)
  intro z hz
  rw [List.mem_singleton.mp hz]
  exact u.side r slot edge

/-- Step 4. Newly labeled vertices include a possible retired g,
while xs contains precisely those selected for append by the operation.
Only the latter need assignment data to validate the scans. -/
structure Arms (m : Model S V) (s t : S) (A : V → V → F)
    (v : VL V) (base real : V → Bool) (paths : V → List V)
    (o : Tree V) (new : V → Prop) (xs : List V) (k h : ℕ) (x y : V) : Prop where
  ord : m.Ordered s A o
  merged : m.separate t x y = false
  upper : o.known x
  unlabeled : ∀ z, new z → ¬o.labeled z
  ancestor : ∀ z, new z → o.known z ∧
    (o.rank (o.parent z) ≤ o.rank (o.parent x) ∨ o.rank (o.parent z) ≤ o.rank y)
  batch : ∀ z ∈ xs, new z
  nd : xs.Nodup
  color : ∀ z, o.labeled z → (base z = true ↔ o.level z % 2 = 0)
  tree : ∀ z ∈ xs, Adj A z (o.parent z)
  paths_on_arms : ∀ z ∈ xs,
    Path.Turn real z (paths z) h (2*k+1-h) (o.level (o.parent z)) ∨
    Path.Turn real z (paths z) (2*k+1-h) h (o.level (o.parent z))
  after : m.vl t = (v.assign xs real paths).read

namespace Arms

variable (a : m.Arms s t A v base real paths o new xs k h x y)

include a

theorem append (r : m.Readout s t A base v) :
    m.Append s t new v xs (fun z => Path.level real (paths z)) := by
  refine ⟨r.read,a.after,?_,a.batch⟩
  intro p z hz nz
  obtain ⟨b,hb⟩ := List.mem_iff_getElem?.mp hz
  exact a.unlabeled _ nz (a.ord.slots p b z (by rw [r.read]; exact hb)).1

theorem sum (hh : h ≤ 2*k+1) {z : V} (hz : z ∈ xs) :
    Path.level real (paths z) + o.level (o.parent z) = 2*k+1 :=
  Path.complement (a.paths_on_arms z hz) (by omega)

theorem side (bi : Bipartite base A) (hh : h ≤ 2*k+1) {z : V} (hz : z ∈ xs) :
    base z = true ↔ Path.level real (paths z) % 2 = 0 := by
  have ne := bi.flip (a.tree _ hz)
  have c := a.color _ (a.ord.pred _ (a.ancestor _ (a.batch z hz)).1)
  have eq := a.sum hh hz
  cases ex : base z <;> cases ey : base (o.parent z) <;> simp [ex,ey] at ne c ⊢ <;> omega

theorem good (r : m.Readout s t A base v) (hh : h ≤ 2*k+1) :
    (v.assign xs real paths).Good base :=
  (a.append r).good r.good a.nd (fun _ hz => a.side r.bi hh hz)

theorem suffix (r : m.Readout s t A base v) (hh : h ≤ 2*k+1)
    (high : m.vl s h i = some x) (low : m.vl s (2*k+1-h) j = some y)
    (trigger : m.edge s x y = true) : m.Suffix s t o new k h i j x y := by
  refine ⟨high,low,trigger,a.merged,a.upper,a.ancestor,?_,?_⟩
  · intro p b z pos nz
    obtain ⟨_,hz,ep⟩ := (a.append r).at_end pos nz
    exact ep ▸ a.sum hh hz
  · intro p b c z w previous next nw
    exact (a.append r).later previous next nw

end Arms

end UMP.HI.Model
