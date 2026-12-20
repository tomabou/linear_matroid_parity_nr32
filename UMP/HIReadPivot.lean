import UMP.HIReadAdvance
import UMP.HIConstructRank

/-!
# Registration of a newly pivoted block

In particular, the age of the new bud follows from the predecessor
of the retiring child g and the old search order. Other pending
vertices remain outside the numerical mask.
-/

namespace UMP.HI.Config
open Model

variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k : ℕ} {d : Step2 V} {H : Finset V}

theorem grant_age (ord : c.model.Ordered s s.A (c.tree s))
    (a : Frame.Labeling c.model s (c.view s) (c.view t) d (cut d.inside d.bud) k)
    (v : d.Valid c.base s.A) : c.height s d.c ≤ k := by
  cases a with
  | immediate pred => exact le_of_eq pred
  | ordinary br grant =>
    obtain ⟨eq,_,g⟩ := ord.child br v.old_g v.gone v.arc.symm
    have mem := State.in_cut.mpr ⟨v.gone,v.old_g.1⟩
    have age := ((grant d.g v.old_g mem).give g).2.1
    change (c.tree s).level ((c.tree s).parent d.g) ≤ k at age
    rw [eq] at age
    exact age

/-- Common numerical and path information for ordinary and immediate
insertions. The bud may be the only vertex left pending in the mask. -/
structure PivotData (c : Config V) (s t : State V F) (k : ℕ) (d : Step2 V) : Prop where
  register : s.Register t k d.inside d.bud
  valid : d.Valid c.base s.A
  matrix : t.A = d.after s.A
  extension : c.Extension s t d
  known : ∀ x, s.known x = true → t.known x = true
  first : t.parent d.bud = d.c
  external : ∀ x, d.inside x = false → t.known x = s.known x ∧ t.parent x = s.parent x
  copy : ∀ x, s.Listed x → t.Listed x
  append : ∀ x, t.labeled x = true → s.labeled x = false →
    x ≠ d.tip → x ≠ d.g → t.Listed x
  separate : s.block d.tip ≠ s.block d.g

namespace PivotData

variable (r : c.PivotData s t k d)
include r

theorem age (ord : c.model.Ordered s s.A (c.tree s))
    (a : Frame.Labeling c.model s (c.view s) (c.view t) d (cut d.inside d.bud) k)
    (prior : c.Age s k) : c.Age t k := by
  intro x pend
  by_cases inside : d.inside x = true
  · have eq : x = d.bud := by
      by_contra ne
      exact Bool.noConfusion ((r.register.assign x inside ne).symm.trans pend.2)
    rw [eq,r.first,r.extension.prior r.extension.anchor]
    exact grant_age ord a r.valid
  · obtain ⟨known,px⟩ := r.external x (Bool.eq_false_iff.mpr inside)
    have kx := known.symm.trans pend.1
    have miss := Bool.eq_false_iff.mpr (fun h => Bool.noConfusion
      ((r.register.keep x h).symm.trans pend.2))
    rw [px,r.extension.prior (x := s.parent x) (ord.pred x kx)]
    exact prior _ ⟨kx,miss⟩

omit [DecidableEq F] in
theorem support (prior : c.OnInput s) : c.OnInput t := by
  intro x y e
  by_cases b : x = d.bud
  · subst x
    exact .inr (.inl r.register.bud.1)
  by_cases tip : x = d.tip
  · subst x
    exact .inl (r.register.assign _ r.valid.t b)
  rw [r.matrix] at e
  obtain ⟨z,hz⟩ := pivot_support r.valid ⟨b,tip⟩ e
  exact (prior _ _ hz).imp (r.register.keep _) (Or.imp (r.known _) id)

theorem advance (ord : c.model.Ordered s s.A (c.tree s))
    (a : Frame.Labeling c.model s (c.view s) (c.view t) d (cut d.inside d.bud) k)
    (prior : c.Facts k s) :
    c.Facts k t ∧ Frame.Move c.model s (c.view s) k (c.view t) := by
  have v := r.valid
  have old := r.extension.fresh
  have tip : d.tip ≠ d.bud := fun e =>
    (v.preserved.flip v.bud_tip) (congrArg c.base e.symm)
  have larger := r.register.enlarge (c := c) prior.blocks
    (State.in_cut.mpr ⟨v.t,tip⟩) (State.in_cut.mpr ⟨v.gone,v.old_g.1⟩) r.separate
  refine ⟨⟨r.support prior.support,r.age ord a prior.age,r.register.blocks prior.blocks,
    prior.active.pivot r.register v r.matrix old r.copy r.append⟩,?_⟩
  have ins : Frame.Insertion (c.view s) (c.view t) d c.base (cut d.inside d.bud) :=
    ⟨v,r.matrix,fun _ => State.in_cut,
      (r.extension.level _ (.inr rfl)).trans r.extension.toSplice.level_tip⟩
  have eq := r.register.add c
  rw [r.matrix] at eq
  rw [eq] at a ins ⊢
  exact .pivot _ _ larger (fun _ h => r.extension.prior h) d c.base ins
    (fun K hk x hx => old x (prior.blocks.covered _ hk _ hx)) a

end PivotData
end UMP.HI.Config
