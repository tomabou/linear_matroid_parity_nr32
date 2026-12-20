import UMP.HIPivotPool
import UMP.HIRoundStamp

/-!
# Dynamic VL tables and the rectangular test budget

Combine the real slot updates with the synchronized scan meter.
Each pool exchange replaces one unused name by a bud of the same
color. Each slot uses one live name. This gives the explicit 3nr
budget for pair tests, including the case of early return. It does
not charge for field operations or for recovering paths.
-/

namespace UMP.HI

variable {S V F : Type} [DecidableEq V] [Field F]
  {base : V → Bool} {v w : VL V} {u z : Finset V} {d : Step2 V}

/-- Local update of the positions held by the numeric search. -/
inductive Reserve (base : V → Bool) (v : VL V) (u : Finset V) : Finset V → Prop
  | same : Reserve base v u u
  | insert (d : Step2 V) (gone : d.g ∈ u) (fresh : d.bud ∉ u)
      (side : base d.bud = base d.g) (unused : ∀ p, d.g ∉ v.bucket p) :
      Reserve base v u (d.swap u)

theorem Reserve.pivot {m : Model S V} {s t : S} {A : V → V → F}
    {new : V → Prop} {xs : List V} {lev : V → ℕ}
    (valid : d.Valid base A) (a : m.Append s t new v xs lev) (mark : new d.g)
    (active : d.g ∈ u) (fresh : d.bud ∉ u) : Reserve base v u (d.swap u) :=
  .insert d active fresh (valid.sideB.trans valid.sideG.symm) (fun p h => a.old p _ h mark)

theorem Reserve.spec {initial : Finset V} (r : Reserve base v u z)
    (c : v.Cover u) (p : Pool base initial u) : v.Cover z ∧ Pool base initial z := by
  cases r with
  | same => exact ⟨c,p⟩
  | insert d gone fresh side unused =>
    refine ⟨?_,.step d p gone fresh side⟩
    intro k x hx
    exact Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨fun eq => unused k (eq ▸ hx),c k x hx⟩)

/-- Appending an empty batch also handles a guard that changes no
labels. -/
structure Allocate (base : V → Bool) (v : VL V) (u : Finset V) (w : VL V) (z : Finset V) : Prop where
  reserve : Reserve base v u z
  write : ∃ (xs : List V) (lev : V → ℕ), w = v.push xs lev ∧ ∀ x ∈ xs, x ∈ z

theorem Allocate.skip : Allocate base v u v u :=
  ⟨.same,[],fun _ => 0,by cases v; simp [VL.push],by simp⟩

theorem Allocate.mono (a : Allocate base v u w z) : v.size ≤ w.size := by
  obtain ⟨xs,lev,rfl,_⟩ := a.write
  intro p
  exact VL.mono

theorem Allocate.spec {initial : Finset V} (a : Allocate base v u w z)
    (old : v.Cover u ∧ Pool base initial u) : w.Cover z ∧ Pool base initial z := by
  obtain ⟨xs,lev,rfl,h⟩ := a.write
  obtain ⟨c,p⟩ := a.reserve.spec old.1 old.2
  exact ⟨c.push h,p⟩

namespace Model

variable {m : Model S V} {r : ℕ} {P : S → Prop} {s : S}

/-- This representation is defined on every state of the executable
model, including the result of a hit. Illegal callbacks can return
the unchanged state. -/
structure Tables (m : Model S V) (base : V → Bool) (r : ℕ) where
  table : S → VL V
  pool : S → Finset V
  read : ∀ s, m.vl s = (table s).read
  good : ∀ s, (table s).Good base
  ordered : ∀ j x, m.input j = some x → base x = true → j < r
  cross : ∀ s x y, m.edge s x y = true → base x ≠ base y
  grow : ∀ s k x y flag,
    let t := m.discover s k x y flag
    Allocate base (table s) (pool s) (table t) (pool t)
  merge : ∀ s k x y,
    let t := m.merge s k x y
    Allocate base (table s) (pool s) (table t) (pool t)

namespace Tables

variable (b : m.Tables base r)

def span : m.Span where
  limit s := (b.table s).size
  vacant := by
    intro s p i hi
    rw [b.read]
    exact VL.vacant hi

def layout : Span.Layout m r where
  base := base
  ordered := b.ordered
  side := by
    intro s k i x hx
    rw [b.read] at hx
    exact (b.good s).side _ _ (VL.member hx)
  cross := b.cross

theorem mono : b.span.AppendOnly :=
  ⟨fun s k x y f => (b.grow s k x y f).mono,fun s k x y => (b.merge s k x y).mono⟩

def Within (s t : S) := (b.table t).Cover (b.pool t) ∧ Pool base (b.pool s) (b.pool t)

theorem preserve {a t : S} {k : ℕ} (step : m.Mutation P a k t) (h : b.Within s a) :
    b.Within s t := by
  cases step with
  | grow => exact (b.grow _ _ _ _ _).spec h
  | blossom => exact (b.merge _ _ _ _).spec h

theorem result (law : m.Law P) (ok : P s) (fit : m.Fits s)
    (c : (b.table s).Cover (b.pool s)) (k : ℕ) :
    b.Within s (m.freeze k s).state := by
  have strong : m.Law (fun t => P t ∧ b.Within s t) :=
    law.strengthen (fun step h => b.preserve step h)
  have result := strong.freeze_spec (s := s) ⟨ok,c,.start⟩ fit k
  cases e : m.freeze k s with
  | done t =>
    rw [e] at result
    exact result.good.2
  | hit t l x y =>
    rw [e] at result
    exact result.1.2

def run (k : ℕ) (s : S) := b.span.countFreeze b.layout.prefixPlan k s

theorem value (k : ℕ) (s : S) : (b.run k s).1 = m.freeze k s :=
  b.span.countFreeze_val _ _ _

theorem tests (law : m.Law P) (ok : P s) (fit : m.Fits s)
    (c : (b.table s).Cover (b.pool s))
    (rows : (part base 0 (b.pool s)).card ≤ r)
    (cols : (part base 1 (b.pool s)).card ≤ m.inputs)
    (k : ℕ) : (b.run k s).2 ≤ 3 * m.inputs * r := by
  obtain ⟨cov,pool⟩ := b.result law ok fit c k
  apply b.mono.tests b.layout.prefixPlan k s (a := 1) (d := 1)
  · intro j hj
    simp [Span.Layout.prefixPlan,hj]
  · intro j hj
    simp [Span.Layout.prefixPlan,hj]
  · rw [one_mul]
    exact ((b.good _).total_le cov pool k 0).trans rows
  · rw [one_mul]
    exact ((b.good _).total_le cov pool k 1).trans cols

/-- Correct sweep outcome and test budget for a single measured
execution. All size inequalities refer to the initial state. -/
theorem spec [Fintype V] {real : V → Bool}
    (pu : m.PathUpdates F P base real) (ok : P s)
    {roots : List V} {A : V → V → F} (start : b.table s = VL.init roots)
    (inPool : ∀ x ∈ roots, x ∈ b.pool s)
    (input : ∀ j y, m.input j = some y → j < m.inputs)
    (bi : Bipartite base A) (rep : ∀ x y, m.edge s x y = true ↔ Adj A x y)
    (rows : (part base 0 (b.pool s)).card ≤ r)
    (cols : (part base 1 (b.pool s)).card ≤ m.inputs) (k : ℕ) :
    Ensures (m.Grown P k) (m.Hit P) (b.run k s).1 ∧
      (b.run k s).2 ≤ 3 * m.inputs * r := by
  have fit := (Bins.of_table (b.read s) (b.good s) pu.width input).fits bi rep
  have c : (b.table s).Cover (b.pool s) := by
    intro p x hx
    rw [start] at hx
    by_cases eq : p = 0
    · exact inPool x (by simpa [VL.init,eq] using hx)
    · simp [VL.init,eq] at hx
  rw [b.value]
  exact ⟨pu.updates.law.freeze_spec ok fit k,b.tests pu.updates.law ok fit c rows cols k⟩

end Tables
end Model
end UMP.HI
