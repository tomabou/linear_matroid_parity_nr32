import UMP.HIRead
import UMP.HIConstructFork

/-!
# Complete blocks and cuts of the executable state

The block representative starts as the identity. A registration
redirects every member of a union of old blocks to its bud. We prove
that old cuts remain inside blocks, and that every two-sided
block is covered by a cut together with one pending bud. Equality
of representatives alone suffices to use this fact.
-/

namespace UMP.HI
open Model Finset

variable {V F : Type} {s t : State V F} {k : ℕ}
  {mask : V → Bool} {b x y : V} {c : Config V} {base : V → Bool}

namespace State

structure Blocks (s : State V F) (base : V → Bool) : Prop where
  closed : ∀ H ∈ s.cuts, ∀ x ∈ H, ∀ y ∈ H, s.block x = s.block y
  covered : ∀ H ∈ s.cuts, ∀ x ∈ H, s.labeled x = true
  pair : ∀ x y, base x ≠ base y → s.block x = s.block y →
    ∃ H ∈ s.cuts, ∃ b, Config.Pending s b ∧ s.block x = s.block b ∧
      (x ∈ H ∨ x = b) ∧ (y ∈ H ∨ y = b)

variable [DecidableEq V]

theorem Blocks.start (c : Config V) (A : V → V → F) : (c.start A).Blocks c.base := by
  constructor
  · simp [Config.start]
  · simp [Config.start]
  · intro x y ne eq
    exact (ne (congrArg c.base eq)).elim

omit [DecidableEq V] in
theorem Blocks.same (h : s.Blocks base) (cuts : t.cuts = s.cuts) (keep : ∀ x y, s.block x = s.block y → t.block x = t.block y)
    (previous : ∀ x y, base x ≠ base y → t.block x = t.block y → s.block x = s.block y)
    (old : ∀ x, s.labeled x = true → t.labeled x = true)
    (pend : ∀ x, Config.Pending s x → Config.Pending t x) : t.Blocks base := by
  constructor
  · rw [cuts]; exact fun K hK x hx y hy => keep _ _ (h.closed K hK x hx y hy)
  · rw [cuts]; exact fun H hH x hx => old x (h.covered H hH x hx)
  · rw [cuts]
    intro x y ne eq
    obtain ⟨H,hH,b,p,e,a⟩ := h.pair x y ne (previous _ _ ne eq)
    exact ⟨H,hH,b,pend b p,keep _ _ e,a⟩

variable [Fintype V]

theorem in_cut : x ∈ cut mask b ↔ mask x = true ∧ x ≠ b := by
  simp [cut]

/-- Local effects of a registration. The fresh representative is in
the mask and cannot name an untouched block. -/
structure Register (s t : State V F) (k : ℕ) (mask : V → Bool) (b : V) : Prop where
  block : t.block = fun x => if mask x then b else s.block x
  cuts : t.cuts = insert (cut mask b) s.cuts
  tick : t.tick = fun H => if H = cut mask b then k else s.tick H
  whole : ∀ x y, s.block x = s.block y → mask x = mask y
  repr : ∀ x, s.block x = b → mask x = true
  inside : mask b = true
  bud : Config.Pending t b
  keep : ∀ x, s.labeled x = true → t.labeled x = true
  assign : ∀ x, mask x = true → x ≠ b → t.labeled x = true
  outside : ∀ x, mask x = false → Config.Pending s x → Config.Pending t x

theorem Register.rewrite (r : Register s t k mask b) (hx : mask x = true) :
    t.block x = b := by
  simp [r.block,hx]

theorem Register.stay (r : Register s t k mask b) (hx : mask x = false) :
    t.block x = s.block x := by
  simp [r.block,hx]

theorem Register.apart (r : Register s t k mask b) (e : t.block x ≠ t.block y) :
    s.block x ≠ s.block y := by
  intro eq
  apply e
  simp only [r.block,r.whole x y eq,eq]

theorem Register.blocks (r : Register s t k mask b) (h : s.Blocks base) : t.Blocks base := by
  constructor
  · intro H hH a ha z hz
    rw [r.cuts] at hH
    rcases mem_insert.mp hH with rfl|old
    · exact (r.rewrite (in_cut.mp ha).1).trans (r.rewrite (in_cut.mp hz).1).symm
    · exact Classical.byContradiction fun ne => r.apart ne (h.closed H old a ha z hz)
  · intro H hH a ha
    rw [r.cuts] at hH
    rcases mem_insert.mp hH with rfl|old
    · exact r.assign _ (in_cut.mp ha).1 (in_cut.mp ha).2
    · exact r.keep a (h.covered H old a ha)
  · intro x y ne eq
    rw [r.cuts]
    have mem : ∀ x, t.block x = b → x ∈ cut mask b ∨ x = b := by
      intro z hz
      by_cases hit : z = b
      · exact .inr hit
      refine .inl (in_cut.mpr ⟨?_,hit⟩)
      cases e : mask z with
      | true => rfl
      | false =>
        have contrary := r.repr z ((r.stay e).symm.trans hz)
        exact Bool.noConfusion (contrary.symm.trans e)
    by_cases merged : t.block x = b
    · exact ⟨_,mem_insert_self _ _,b,r.bud,merged.trans (r.rewrite r.inside).symm,
        mem x merged,mem y (eq.symm.trans merged)⟩
    have outx := Bool.eq_false_iff.mpr (fun a => merged (r.rewrite a))
    have outy := Bool.eq_false_iff.mpr (fun a => merged (eq.trans (r.rewrite a)))
    have prev := ((r.stay outx).symm.trans eq).trans (r.stay outy)
    obtain ⟨K,hK,z,p,xz,rest⟩ := h.pair x y ne prev
    have outz := (r.whole _ _ xz).symm.trans outx
    exact ⟨K,mem_insert_of_mem hK,z,r.outside z outz p,
      ((r.stay outx).trans xz).trans (r.stay outz).symm,rest⟩

/-- The pair triggering a merger, or a fresh tip and an old interior
vertex, witnesses strict growth over every previous cut. -/
theorem Register.enlarge (r : Register s t k mask b) (h : s.Blocks base)
    (hx : x ∈ cut mask b) (hy : y ∈ cut mask b) (cross : s.block x ≠ s.block y) :
    (c.view s).Enlarge (cut mask b) := by
  refine ⟨fun old => cross (h.closed _ old x hx y hy),⟨x,hx⟩,?_⟩
  intro K old a ha inside z hz
  have m := (r.whole _ _ (h.closed K old a ha z hz)).symm.trans (in_cut.mp inside).1
  refine in_cut.mpr ⟨m,?_⟩
  intro eq
  subst z
  exact Bool.noConfusion ((r.keep _ (h.covered _ old _ hz)).symm.trans r.bud.2)

theorem Register.add (r : Register s t k mask b) (c : Config V) :
    c.view t = (c.view s).add k (cut mask b) t.A (c.tree t) := by
  simp only [Config.view,Frame.add,r.cuts,r.tick]

end State
end UMP.HI
