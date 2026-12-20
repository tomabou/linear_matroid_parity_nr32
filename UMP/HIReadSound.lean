import UMP.HIReadBlocks
import UMP.HIConstructRun

/-!
# From registered blocks and persistent slots to the soundness of a frame

A labeled vertex outside VL is sealed within its current block.
The numerical pivot cannot change such an old row or column.
The only vertices that require a new seal are the tip and g.
-/

namespace UMP.HI
open Model

variable {V F : Type} [Field F] {s t : State V F} {x y : V} {c : Config V}

namespace State

def Sealed (s : State V F) (x : V) :=
  ∀ y, Adj s.A x y → s.block x = s.block y

def Listed (s : State V F) (x : V) := ∃ p, x ∈ s.vl.bucket p

def Available (s : State V F) :=
  ∀ x, s.labeled x = true → s.Listed x ∨ s.Sealed x

theorem Available.start [DecidableEq V] (c : Config V) (A : V → V → F) :
    (c.start A).Available := by
  intro x hx
  exact .inl ⟨0,by simpa [Config.start,VL.init] using hx⟩

theorem Available.same (ok : s.Available) (table : t.A = s.A)
    (copy : ∀ x, s.Listed x → t.Listed x)
    (keep : ∀ x y, s.block x = s.block y → t.block x = t.block y)
    (assign : ∀ x, t.labeled x = true → s.labeled x = false → t.Listed x) :
    t.Available := by
  intro x hx
  cases label : s.labeled x with
  | false => exact .inl (assign _ hx label)
  | true =>
    rcases ok x label with listed | quiet
    · exact .inl (copy _ listed)
    · refine .inr (fun y e => keep x y (quiet y ?_))
      rwa [← table]

omit [Field F] in
theorem Listed.push {xs : List V} {lev : V → ℕ}
    (eq : t.vl = s.vl.push xs lev) (a : s.Listed x) : t.Listed x := by
  obtain ⟨p,h⟩ := a
  exact ⟨p,by rw [eq]; exact VL.mem_push.mpr (.inl h)⟩

variable [DecidableEq V] [Fintype V]
  {k : ℕ} {d : Step2 V} {base : V → Bool}

theorem Available.pivot (ok : s.Available) (r : Register s t k d.inside d.bud)
    (v : d.Valid base s.A) (matrix : t.A = d.after s.A)
    (old : ∀ x, s.labeled x = true → d.old x)
    (copy : ∀ x, s.Listed x → t.Listed x)
    (assign : ∀ x, t.labeled x = true → s.labeled x = false →
      x ≠ d.tip → x ≠ d.g → t.Listed x) : t.Available := by
  intro x hx
  by_cases special : x = d.tip ∨ x = d.g
  · right
    intro y edge
    rw [matrix] at edge
    have inside : d.inside y = true := by
      by_contra no
      rcases special with rfl|rfl
      · exact v.no_tip (Bool.eq_false_iff.mpr no) edge
      · exact v.retired (Bool.eq_false_iff.mpr no) edge
    have ix : d.inside x = true := by rcases special with rfl|rfl; exact v.t; exact v.gone
    exact (r.rewrite ix).trans (r.rewrite inside).symm
  cases label : s.labeled x with
  | false => exact .inl (assign _ hx label (fun eq => special (.inl eq)) (fun eq => special (.inr eq)))
  | true =>
    rcases ok x label with listed | quiet
    · exact .inl (copy _ listed)
    · right
      intro y edge
      rw [matrix] at edge
      have fixed := v.unchanged (old _ label) (fun z e => r.whole _ _ (quiet _ e)) (y := y)
      exact Classical.byContradiction fun ne => r.apart ne (quiet y (fixed.mp edge))

end State

namespace Config

variable [DecidableEq V] [Fintype V] [DecidableEq F]

theorem sound (ord : c.model.Ordered s s.A (c.tree s)) (bi : Bipartite c.base s.A)
    (bl : s.Blocks c.base) (active : s.Available) : (c.view s).Sound c.model s := by
  refine ⟨ord,fun _ _ => edge_iff,?_,?_,bl.covered⟩
  · intro x y label edge sep
    have ne : s.block x ≠ s.block y := by simpa [model,interface] using sep
    obtain ⟨p,hp⟩ := (active x label).resolve_right (fun q => ne (q _ edge))
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
    have eq := (ord.slots p i x hi).2
    exact ⟨i,by change c.model.vl s ((c.tree s).level x) i = some x; rwa [eq]⟩
  · intro x y e sep
    have eq : s.block x = s.block y := by simpa [model,interface] using sep
    obtain ⟨K,hK,b,⟨known,pend⟩,_,a⟩ := bl.pair _ _ (bi.flip e) eq
    exact ⟨K,hK,b,known,by simpa [view,tree] using pend,a⟩

theorem ordered_start (c : Config V) (A : V → V → F) :
    c.model.Ordered (c.start A) A (c.tree (c.start A)) := by
  constructor
  · intro p i x e
    have hx := VL.member (v := (c.start A).vl) (p := p) (i := i) (x := x) e
    by_cases hp : p = 0
    · subst p
      simp only [start,VL.init,ite_true] at hx
      exact ⟨by simpa [tree,start] using hx, root_height hx⟩
    · simp [start,VL.init,hp] at hx
  · simp [tree,start]
  · intro x y hx hy eq
    change c.height (c.start A) x * _ + _ = c.height (c.start A) y * _ + _ at eq
    simp only [tree,start,decide_eq_true_eq] at hx hy
    rw [root_height hx, root_height hy, zero_mul,zero_add,zero_add] at eq
    exact (List.idxOf_inj hx).mp eq
  · intro x y hx hy _
    simp only [tree,start,decide_eq_true_eq] at hx hy
    exact le_of_eq ((root_height hx).trans (root_height hy).symm)
  · simp [tree,start]
  · simp [tree,start]
  · simp [tree,start]

end Config
end UMP.HI
