import UMP.HIRoundChart
import UMP.HIPivotUpdates
import UMP.HIRoundRect

/-!
# From the actual path operations to the first-cut grants

The upper scanner uses the list of vertices to be appended. The
first-cut proof additionally needs the level of the retiring vertex.
A split of the high arm at the retired vertex suffices. Neither a
post-update level sum nor an upper bound on the retired label is
required.
-/

namespace UMP.HI.Model

variable {V F S : Type} {f g : Frame V F} {x y z : V} {q : List V}
  {base real : V → Bool} {k h i j : ℕ} {u v : V}

namespace Frame

/-- A path is left alone or gets a single zero-mass dummy insertion. -/
theorem stable_of_paths {o : Tree V}
    (paths : ∀ x, f.o.labeled x → ∃ p : List V, Path.At real p (f.o.level x) ∧
      (o.level x = Path.level real p ∨
        ∃ a b bud tip, p = a ++ b ∧ real bud = false ∧ real tip = false ∧
          o.level x = Path.level real (Path.splice a bud tip b))) :
    f.Stable o := by
  intro x old
  obtain ⟨p,h,same|⟨a,b,bud,tip,eq,nb,nt,hx⟩⟩ := paths x old
  · exact same.trans h.level
  · subst p
    exact hx.trans (h.splice nb nt).level

theorem immediate_age {bud tip : V} (a : Path.At real q k) (nb : real bud = false)
    (nt : real tip = false) (lx : real x = true) (ly : real y = true)
    (assign : g.o.level z = Path.level real ((q ++ [bud,tip]) ++ [x,y]) ∨
      g.o.level z = Path.level real ((q ++ [bud,tip]) ++ [y,x])) :
    g.o.level z = k+1 := by
  obtain ⟨left,right⟩ := a.immediate nb nt lx ly
  exact assign.elim (fun e => e.trans left.level) (fun e => e.trans right.level)

end Frame

variable [Field F] {m : Model S V} {s t : S} {table : VL V}
  {paths : V → List V} {new : V → Prop} {xs : List V}

/-- Derive the grant for an old vertex of the union. For a new
vertex absent from the append batch, describe only its old split and
the Step 4 path built from it. In the fresh-dummy case the retiring
vertex is the successor of c on the high arm. -/
theorem Arms.grant [DecidableEq V]
    (a : m.Arms s t f.A table base real paths f.o new xs k h u v)
    (r : m.Readout s t f.A base table)
    (kh : k < h) (hh : h ≤ 2*k+1)
    (high : m.vl s h i = some u) (low : m.vl s (2*k+1-h) j = some v)
    (trigger : m.edge s u v = true)
    (stable : f.Stable g.o)
    (fresh : ¬f.o.labeled z → new z)
    (read : new z → g.o.level z = Path.level real (paths z))
    (retired : new z → z ∉ xs → ∃ p tail other, z ∉ p ∧
      Path.At real p (f.o.level (f.o.parent z)) ∧ Path.At real (p ++ z :: tail) h ∧
      Path.At real other (2*k+1-h) ∧ paths z = Path.upper other (p ++ z :: tail) z) :
    f.Grant g k z := by
  refine ⟨stable z,?_⟩
  intro old
  have nz := fresh old
  have slots := (a.append r).slots r.old r.unseen r.apart
  have late := slots.late a.ord (a.suffix r hh high low trigger) nz
  have sum : Path.level real (paths z) + f.o.level (f.o.parent z) = 2*k+1 := by
    by_cases live : z ∈ xs
    · exact a.sum hh live
    obtain ⟨p,tail,other,hz,pre,arm,opp,actual⟩ := retired nz live
    rw [actual]
    have turn := Path.Turn.of_split hz pre arm opp
    exact turn.upper.2.trans (by omega)
  exact ⟨(a.ancestor _ nz).1,by omega,by rw [read nz]; omega⟩

variable [DecidableEq V] [Fintype V] {P : S → Prop} {view : S → Frame V F}
  {σ : V → Status}

/-- Start with roots alone. The resulting matrix has feasible prices
at the pre-Grow freeze of §2.1, or at the later post-Grow pause. -/
theorem PathUpdates.inspected (pu : m.PathUpdates F P base real)
    (tr : Frame.Tracking view m P) {roots : List V} (ok : P s)
    (read : m.vl s = (VL.init roots).read)
    (nd : roots.Nodup) (rows : ∀ x ∈ roots, base x = true)
    (input : ∀ j y, m.input j = some y → j < m.inputs)
    (bi : Bipartite base (view s).A) (empty : (view s).cuts = ∅)
    (stop : m.rounds k s = .done t ∨ m.freeze k s = .done t)
    (status : (view t).Read m t k σ) :
    let D := (view t).chart k σ
    D.Clock (view t).time ∧ D.Inspected (view t).time (view t).A ∧ D.Feasible (view t).A :=
  tr.inspected pu.updates.law ok
    ((Bins.of_table read (.init nd rows) pu.width input).fits bi (tr.sound s ok).edge)
    empty stop status

end UMP.HI.Model

namespace UMP.HI.Model.Span

variable {S V : Type} {m : Model S V} {b : Span m} {r : ℕ}

/-- The same rectangular bound at the pre-Grow pause, using only the
slots allocated up to that precise state. -/
theorem AppendOnly.rounds_rectangular (mono : b.AppendOnly) (l : Layout m r) (k : ℕ) (s : S)
    {a d : ℕ} (even : Charge k 0 (b.limit (m.rounds k s).state) a r)
    (odd : Charge k 1 (b.limit (m.rounds k s).state) d m.inputs) :
    (b.countRounds l.prefixPlan k s).2 ≤ (a+d+a*d)*m.inputs*r := by
  have hs := (mono.rounds l.prefixPlan k s).2
  rw [countRounds_val] at hs
  have ce : ∀ j, j%2 = 0 → l.prefixPlan.size j ≤ m.inputs := by
    intro j hj
    simp [Layout.prefixPlan,hj]
  have co : ∀ j, j%2 = 1 → l.prefixPlan.size j ≤ r := by
    intro j hj
    simp [Layout.prefixPlan,hj]
  refine (hs.trans ((Nat.le_add_right _ _).trans (rounds_sum _ ce co))).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ even.total_le)
    (Nat.mul_le_mul_right _ odd.total_le)) (Nat.mul_le_mul even.total_le odd.total_le)).trans ?_
  exact le_of_eq (by ring)

end UMP.HI.Model.Span

namespace UMP.HI.Model

variable {S V F : Type} [Field F] [DecidableEq V] [Fintype V]
  {m : Model S V} {P : S → Prop} {view : S → Frame V F}
  {real : V → Bool} {s t : S} {k r a d c : ℕ} {σ : V → Status}

/-- The actual metered computation stops before Grow(k). This is a
bound on pair tests. It does not charge for constructing the arms,
updating vertex sets or performing field operations inside a pivot. -/
theorem PathUpdates.before {b : Span m} (l : Span.Layout m r)
    (pu : m.PathUpdates F P l.base real) (tr : Frame.Tracking view m P)
    {roots : List V} (ok : P s) (read : m.vl s = (VL.init roots).read)
    (nd : roots.Nodup) (rows : ∀ x ∈ roots, l.base x = true)
    (input : ∀ j y, m.input j = some y → j < m.inputs)
    (bi : Bipartite l.base (view s).A) (empty : (view s).cuts = ∅)
    (mono : b.AppendOnly) (stop : b.countRounds l.prefixPlan k s = (.done t,c))
    (even : Span.Charge k 0 (b.limit t) a r)
    (odd : Span.Charge k 1 (b.limit t) d m.inputs)
    (status : (view t).Read m t k σ) :
    let D := (view t).chart k σ
    c ≤ (a+d+a*d)*m.inputs*r ∧ D.Clock (view t).time ∧
      D.Inspected (view t).time (view t).A ∧ D.Feasible (view t).A := by
  have out : m.rounds k s = .done t := by
    rw [← b.countRounds_val l.prefixPlan,stop]
  have cost := mono.rounds_rectangular (a := a) (d := d) l k s
    (by rw [out]; exact even) (by rw [out]; exact odd)
  rw [stop] at cost
  exact ⟨cost,pu.inspected tr ok read nd rows input bi empty (.inl out) status⟩

end UMP.HI.Model
