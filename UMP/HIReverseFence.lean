import UMP.HIReverseCore
import UMP.HIRoundChart

/-!
# The cut protecting a tip

The cut at birth omits the bud. A contact of its tip is either inside
that cut or goes to the bud. A later mask is constant on the old cut
by enlargement. It suffices to check that it also agrees on mates,
without any arithmetic assumption about a later pivot.
-/

namespace UMP.HI.Reverse
open Frozen Model

variable {V F : Type}

def tip (p : Pivot V) := if p.tipRow then p.row else p.col
def bud (p : Pivot V) := if p.tipRow then p.col else p.row

@[simp] theorem tip_pivot (d : Step2 V) : tip d.pivot = d.tip := by
  cases e : d.tipRow <;> simp [tip,Step2.pivot,e]

@[simp] theorem bud_pivot (d : Step2 V) : bud d.pivot = d.bud := by
  cases e : d.tipRow <;> simp [bud,Step2.pivot,e]

/-- The vertex naming discipline of the numerical implementation. -/
structure Places (O : Set V) (mate : V → V) (f : Frame V F) (d : Step2 V) : Prop where
  reserve : ∀ x ∈ O, d.old x
  pair : mate d.tip = d.bud
  agree : ∀ K ∈ f.cuts, ∀ x ∈ K, d.inside x = d.inside (mate x)

variable [Field F] {O : Set V} {mate : V → V} {f g : Frame V F}
    {d : Step2 V} {base : V → Bool} {H : Finset V} {p : Pivot V}

/-- The witness is an actual cut in the current frame. -/
def Fence (mate : V → V) (f : Frame V F) (p : Pivot V) : Prop :=
  mate (tip p) = bud p ∧ ∃ K ∈ f.cuts, tip p ∈ K ∧
    ∀ y, Adj f.A (tip p) y → y ∈ K ∨ y = bud p

variable [DecidableEq V]

/-- The numerical projection of an insertion, with the old-cut and
name tests performed before the Step 2 update. -/
structure Insert (O : Set V) (mate : V → V) (f g : Frame V F)
    (d : Step2 V) (base : V → Bool) (H : Finset V) : Prop where
  place : Places O mate f d
  grow : f.Enlarge H
  fresh : ∀ K ∈ f.cuts, ∀ x ∈ K, d.old x
  value : Frame.Insertion f g d base H
  cuts : g.cuts = insert H f.cuts

theorem Insert.fence (e : Insert O mate f g d base H) : Fence mate g d.pivot := by
  have he : d.tip ≠ d.bud := fun eq =>
    e.value.valid.preserved.flip e.value.valid.bud_tip (congrArg base eq.symm)
  rw [Fence,tip_pivot,bud_pivot]
  refine ⟨e.place.pair,H,by rw [e.cuts]; simp,(e.value.cut _).mpr ⟨e.value.valid.t,he⟩,?_⟩
  intro y hy
  rw [e.value.update] at hy
  by_cases h : y = d.bud
  · exact Or.inr h
  · refine Or.inl ((e.value.cut _).mpr ⟨?_,h⟩)
    exact Bool.eq_true_of_not_eq_false (fun ho => e.value.valid.no_tip ho hy)

theorem Insert.constant (e : Insert O mate f g d base H)
    {K : Finset V} (hk : K ∈ f.cuts) {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    d.inside x = d.inside y := by
  apply Bool.eq_iff_iff.mpr
  have inside (z : V) (hz : z ∈ K) : d.inside z = true ↔ z ∈ H :=
    ⟨fun h => (e.value.cut z).mpr ⟨h,(e.fresh K hk z hz).1⟩,
      fun h => ((e.value.cut z).mp h).1⟩
  rw [inside x hx,inside y hy]
  exact ⟨fun xh => e.grow.whole K hk x hx xh hy,fun yh => e.grow.whole K hk y hy yh hx⟩

theorem Insert.locality (e : Insert O mate f g d base H) (q : Fence mate f p) :
    d.old (tip p) ∧ ∀ y, Adj f.A (tip p) y → d.inside (tip p) = d.inside y := by
  obtain ⟨he,K,hK,hx,quiet⟩ := q
  refine ⟨e.fresh K hK _ hx,?_⟩
  intro y hy
  rcases quiet y hy with hk | rfl
  · exact e.constant hK hx hk
  · rw [← he]
    exact e.place.agree K hK _ hx

theorem Insert.protects (e : Insert O mate f g d base H) (q : Fence mate f p) :
    d.copy.Protected f.A p := by
  have h := (e.locality q).2
  cases hp : p.tipRow <;> simp [tip,hp] at h <;> simp [Insertion.Protected,Step2.copy,hp]
  · exact fun i hi => Classical.byContradiction fun hn => hi (h i (.inr hn)).symm
  · exact fun j hj => Classical.byContradiction fun hn => hj (h j (.inl hn))

theorem Insert.keeps (e : Insert O mate f g d base H) (q : Fence mate f p) :
    Fence mate g p := by
  obtain ⟨old,locality⟩ := e.locality q
  obtain ⟨he,K,hK,hx,quiet⟩ := q
  refine ⟨he,K,by rw [e.cuts]; exact Finset.mem_insert_of_mem hK,hx,?_⟩
  intro y hy
  rw [e.value.update] at hy
  exact quiet y ((e.value.valid.unchanged old locality).mp hy)

end UMP.HI.Reverse
