import UMP.HIReadPivot
import UMP.HIConstructLower

/-!
# Concrete Grow, including the immediate dummy and both first-cut labels

All facts below concern the old state and the original line. The
matrix, redirected predecessors, queue append, complementary labels,
new cut and its timestamp are computed by the implementation.
-/

namespace UMP.HI.Config
open Model

variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
  {c : Config V} {s : State V F} {k i j : ℕ} {u y x : V} {d : Step2 V}

structure Local (c : Config V) (s : State V F) : Prop extends c.Core s where
  fixed : ∀ x, s.known x = false → s.block x = x
  budget : Bounded s
  paths : ∀ x, s.labeled x = true → ∀ z ∈ s.path x, s.known z = true ∨ s.labeled z = true

theorem Local.single_name (h : c.Local s) (hx : s.known x = false) (z : V) :
    s.block z = x ↔ z = x :=
  ⟨fun eq => h.single x hx z (eq.trans (h.fixed _ hx).symm),
   fun eq => eq.symm ▸ h.fixed _ hx⟩

theorem Local.line (h : c.Local s) (p : c.Virgin s y)
    (side : c.base (c.mate y) = c.base y) : c.FreshLine s y :=
  ⟨fun _ hx => p.fresh _ (pair_iff.mp hx),
    fun _ hx => h.single_name (p.fresh _ (pair_iff.mp hx)).1,side.symm⟩

section Immediate

variable (h : c.Local s) (sp : c.Space s) (p : c.Virgin s y)
  (made : d = c.make s u y (c.pair y)) (lab : s.labeled u = true)
  (arc : Adj s.A u y) (both : Adj s.A u (c.mate y))

include h sp p made lab arc

theorem immediate_valid : d.Valid c.base s.A := by
  subst d
  obtain ⟨a,b⟩ := p.away (.inl lab)
  exact h.valid sp lab arc (by simp [pair,a,b]) (by simp [pair])

include both

theorem immediate_register :
    s.Register (c.instant s k u y d) k d.inside d.bud := by
  have valid := immediate_valid h sp p made lab arc
  have from_pair : ∀ a, c.pair y a = true → d.inside a = true := by
    intro a ha
    simp [made,make,ha]
  have no : d.bud ≠ y ∧ d.bud ≠ c.mate y :=
    ⟨(valid.old_of_adj arc.symm).1.symm,(valid.old_of_adj both.symm).1.symm⟩
  have diff := Ne.symm (fun e => (valid.preserved.flip valid.bud_tip) (congrArg c.base e))
  have idle : s.known d.bud = false := by rw [made]; exact sp.free _
  refine ⟨?_,rfl,rfl,?_,?_,valid.b,?_,?_,?_,?_⟩
  · funext x
    by_cases a : c.pair y x = true
    · simp [instant,State.join,from_pair _ a]
    · simp [instant,State.join,lower,State.pivot,prepare,a]
  · subst d
    exact h.whole sp (h.pair_whole p)
  · intro z eq
    rw [(h.single_name idle _).mp eq]
    exact valid.b
  · have unl : s.labeled d.bud = false := by rw [made]; exact sp.spare _
    have ne := Ne.symm diff
    simp [Pending,instant,State.join,lower,State.pivot,unl,prepare,ne,no]
  · intro x hx
    simp [instant,State.join,lower,State.pivot,prepare,hx]
  · intro x hx ne
    have cases' : x = y ∨ x = c.mate y ∨ x = d.tip := by
      rw [made] at hx ne ⊢
      simp only [make,Bool.or_eq_true,beq_iff_eq,pair] at hx ne
      tauto
    rcases cases' with rfl|rfl|rfl <;> simp [instant,State.join,lower,State.pivot]
  · intro x out pend
    have out' : ¬c.pair y x = true := fun e => Bool.noConfusion ((from_pair x e).symm.trans out)
    have nx : x ≠ d.tip := fun e => Bool.noConfusion ((e ▸ out : d.inside d.tip = false).symm.trans valid.t)
    simp [pair] at out'
    simp [Pending,instant,State.join,lower,State.pivot,prepare,pend.1,pend.2,nx,out']

theorem immediate_data :
    c.PivotData s (c.instant s k u y d) k d := by
  have v := immediate_valid h sp p made lab arc
  have eq : d.c = u := by rw [made]; rfl
  have ey : d.g = y := by rw [made]; rfl
  have root : s.labeled d.c = true := eq.symm ▸ lab
  have splice : c.Splice s d := by
    refine ⟨h.budget,root,?_,?_,?_,?_⟩
    · subst d; exact fun _ a => sp.old (.inl a)
    · subst d; exact sp.dummy _
    · subst d; exact sp.dummy _
    · intro x hx hit
      obtain ⟨z,hz,e⟩ := List.any_eq_true.mp hit
      have used := (h.paths x hx z hz).symm
      obtain ⟨a,b⟩ := p.away used
      subst d
      have old := sp.old (y := y) (u := u) (mask := c.pair y) used
      simp [make,Step2.old] at old
      simp [make,pair,a,b,old] at e
  have ex := p.extend (k := k) splice
    ⟨(v.old_of_adj arc.symm).2.symm,(v.old_of_adj both.symm).2.symm⟩
  rw [eq] at ex
  refine ⟨immediate_register h sp p made lab arc both,v,rfl,ex,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    simp [instant,State.join,lower,State.pivot,prepare,hx]
  · simp [instant,State.join,lower,State.pivot,State.redirect]
  · intro x out
    have old := v.outside out
    have miss : ¬c.pair y x = true := by
      intro e
      rw [made] at out
      simp [make,e] at out
    simp [instant,State.join,lower,State.pivot,State.redirect,old.1,old.2,out,prepare,miss]
    rw [beq_eq_false_iff_ne.mpr old.1,beq_eq_false_iff_ne.mpr old.2]; simp
  · exact fun _ old => State.Listed.push rfl old
  · intro x hx miss nt ng
    rw [ey] at ng
    have eqx : x = c.mate y := by
      simpa [instant,State.join,lower,State.pivot,prepare,miss,nt,ng] using hx
    subst x
    exact ⟨_,VL.mem_push.mpr (.inr ⟨List.mem_singleton_self _,rfl⟩)⟩
  · have free : s.known d.tip = false := by rw [made]; exact sp.free _
    exact fun e => v.old_g.2 (h.single _ free _ e.symm)

end Immediate

theorem Local.grow (h : c.Local s) (sp : c.Space s) (facts : c.Facts k s)
    (slot : c.model.vl s k i = some u) (inp : (c.model (F := F)).input j = some y)
    (un : c.model.unseen s y = true) (e : c.model.edge s u y = true) :
    let t := c.discover s k u y (c.model.edge s u (c.mate y))
    c.Facts k t ∧ Frame.Move c.model s (c.view s) k (c.view t) := by
  obtain ⟨p,_,side,ry,rz⟩ := h.virgin inp un
  obtain ⟨lab,lev⟩ := h.ord.slots k i u slot
  cases flag : c.model.edge s u (c.mate y) with
  | false => exact (h.line p side).plain u facts h.ord lab lev
  | true =>
    let d := c.make s u y (c.pair y)
    have r := immediate_data (k := k) (d := d) h sp p rfl lab (edge_iff.mp e) (edge_iff.mp flag)
    apply r.advance h.ord _ facts
    refine .immediate lev ?_
    intro x ox hx
    have mem := (State.in_cut.mp hx).1
    simp only [d,make, Bool.or_eq_true, beq_iff_eq] at mem
    have pairx := (mem.resolve_right ox.2).resolve_right ox.1
    have pre : Path.At c.real (s.path u) k := lev ▸ h.mass u lab
    have paths := pre.immediate (sp.dummy (!c.base u)) (sp.dummy (c.base u)) ry rz
    change c.height (c.instant s k u y d) x = k+1
    simp only [height,instant,State.join,lower]
    split
    · exact paths.1.level
    · next neq =>
      have eq := (pair_names.mp pairx).resolve_right neq
      rw [ite_eq_left (And.intro eq (show (some d.tip).isSome = true from rfl))]
      exact paths.2.level

end UMP.HI.Config
