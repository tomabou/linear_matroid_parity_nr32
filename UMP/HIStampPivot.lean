import UMP.HIStampGrow
import UMP.HIReadPivot

/-!
# Stamps at a pivot registration

The register supplies the actual new cut. The three properties needed
about its bud follow from the concrete step's freshness, parent pointer
and zero-mass insertion. All older pending endpoints outside the cut keep
their parents. The Step 4 grant closes the remaining ones.
-/

namespace UMP.HI.Config

open Model Model.Frame Finset

variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {E : Finset (V × V)} {k : ℕ}
    {u y x : V} {d : Step2 V} {mask : V → Bool} {b : V}

theorem register_change (r : s.Register t k mask b)
    (ord : c.model.Ordered s s.A (c.tree s))
    (en : (c.view s).Enlarge (cut mask b))
    (stable : ∀ x, s.labeled x = true → c.height t x = c.height s x)
    (grant : ∀ x ∈ cut mask b, s.known x = true → Frame.Grant (c.view s) (c.view t) k x)
    (stay : ∀ x ∉ cut mask b, s.known x = true → t.parent x = s.parent x) :
    Change (c.view s) (c.view t) k (cut mask b) := by
  refine ⟨.inr ⟨en,?_,?_,?_⟩,fun x hx => ⟨r.keep x hx,stable x hx⟩,
    fun x hx => r.assign x (State.in_cut.mp hx).1 (State.in_cut.mp hx).2,
    fun x hx known un => ((grant x hx known).give un).2,?_⟩
  · intro K
    simp [view,r.cuts]
  · simp [view,r.tick]
  · intro K hK
    have ne : K ≠ cut mask b := fun eq => en.fresh (eq ▸ hK)
    simp [view,r.tick,ne]
  · intro x hx known un
    have pending : Pending t x := by
      by_cases inside : mask x = true
      · have eq : x = b := by
          by_contra h
          exact hx (State.in_cut.mpr ⟨inside,h⟩)
        exact eq.symm ▸ r.bud
      exact r.outside x (Bool.eq_false_iff.mpr inside) ⟨known,Bool.eq_false_iff.mpr un⟩
    refine ⟨pending.1,Bool.eq_false_iff.mp pending.2,?_⟩
    change c.height t (t.parent x) = c.height s (s.parent x)
    rw [stay x hx known]
    exact stable _ (ord.pred _ known)

structure Connected (c : Config V) (s : State V F) (E : Finset (V × V)) : Prop where
  roots : ∀ x ∈ c.roots, s.known x = false
  real : ∀ e ∈ E, s.known e.1 = true ∨ s.known e.2 = true → s.block e.1 = s.block e.2
  dummy : ∀ e ∈ s.dummy, s.block e.1 = s.block e.2

structure Allocated (s : State V F) (E : Finset (V × V)) (d : Step2 V) : Prop where
  active : ∀ z, s.known z = true → d.old z
  real : ∀ e ∈ E, d.old e.1 ∧ d.old e.2

namespace PivotData

variable (r : c.PivotData s t k d)
include r

omit [DecidableEq F] in
theorem different : d.tip ≠ d.bud := fun e =>
  (r.valid.preserved.flip r.valid.bud_tip) (congrArg c.base e.symm)

omit [DecidableEq F] in
theorem stamp_insert (h : s.Blocks c.base) :
    Inserted (c.view s) (c.view t) (cut d.inside d.bud) (d.tip,d.bud) := by
  refine ⟨?_,State.in_cut.mpr ⟨r.valid.t,r.different⟩,fun h => (State.in_cut.mp h).2 rfl,
    ⟨r.register.bud.1,Bool.eq_false_iff.mp r.register.bud.2⟩,?_⟩
  · intro K hK
    exact ⟨fun ht => (r.extension.fresh _ (h.covered K hK _ ht)).2 rfl,
      fun hb => (r.extension.fresh _ (h.covered K hK _ hb)).1 rfl⟩
  · change c.height t d.tip = c.height t (t.parent d.bud)
    rw [r.first,r.extension.prior r.extension.anchor]
    exact (r.extension.level _ (.inr rfl)).trans r.extension.toSplice.level_tip

theorem stamp_change (ord : c.model.Ordered s s.A (c.tree s))
    (h : s.Blocks c.base) (old : ∀ z, s.known z = true → d.old z)
    (grant : ∀ x, d.old x → x ∈ cut d.inside d.bud → s.known x = true →
      Frame.Grant (c.view s) (c.view t) k x) :
    Change (c.view s) (c.view t) k (cut d.inside d.bud) := by
  have en := r.register.enlarge (c := c) h
    (State.in_cut.mpr ⟨r.valid.t,r.different⟩)
    (State.in_cut.mpr ⟨r.valid.gone,r.valid.old_g.1⟩) r.separate
  refine register_change r.register ord en (fun _ h => r.extension.prior h)
    (fun x hx known => grant x (old x known) hx known) ?_
  intro x out known
  have ext := Bool.eq_false_iff.mpr (fun eq => out (State.in_cut.mpr ⟨eq,(old x known).1⟩))
  exact (r.external _ ext).2

omit [DecidableEq F] in
theorem stamp_whole (st : c.Marked E s) (links : c.Connected s E) (fresh : Allocated s E d)
    (ins : t.dummy = insert (d.tip,d.bud) s.dummy)
    (roots : ∀ x ∈ c.roots, d.inside x = false)
    (real : ∀ e ∈ E, d.inside e.1 = d.inside e.2) :
    Whole c.roots.toFinset E t.dummy (cut d.inside d.bud) := by
  refine Whole.of_mask d.inside (d.tip,d.bud) (fun _ => State.in_cut)
    (fun _ hx => roots _ (List.mem_toFinset.mp hx))
    (fun e he => ⟨real e he,(fresh.real _ he).1.1,(fresh.real _ he).2.1⟩)
    (by rw [ins]; exact mem_insert_self _ _) r.valid.t r.different ?_
  intro q hq ne
  rw [ins] at hq
  have old := (mem_insert.mp hq).resolve_left ne
  obtain ⟨l,h⟩ := Stamps.dummy st _ old
  refine ⟨r.register.whole _ _ (links.dummy q old),(r.extension.fresh _ l).1,?_⟩
  rcases h with a|a
  · exact (fresh.active _ a.2.1).1
  · exact (r.extension.fresh _ a.1).1

end PivotData

end UMP.HI.Config
