import UMP.HIPivotUpdates
import UMP.HIRoundRect

/-!
# Storage for active labels

The new bud takes the retiring vertex's place, on the same side.
The new tip needs no VL slot. Consequently the number of even and
odd slots is bounded separately by the initial row and column counts,
even if the ambient type reserves many more dummy positions.
-/

namespace UMP.HI

open Finset

variable {V F : Type} [Field F] {base : V → Bool} {A : V → V → F}
  {d : Step2 V} {u w : Finset V} {v : VL V} {k e : ℕ}

def part (base : V → Bool) (e : ℕ) (u : Finset V) :=
  u.filter (fun x => base x = true ↔ e = 0)

def VL.Cover (v : VL V) (u : Finset V) := ∀ p x, x ∈ v.bucket p → x ∈ u

theorem VL.Cover.push {xs : List V} {lev : V → ℕ}
    (c : v.Cover u) (inPool : ∀ x ∈ xs, x ∈ u) : (v.push xs lev).Cover u := by
  intro p x hx
  exact (VL.mem_push.mp hx).elim (c _ _) (fun h => inPool _ h.1)

variable [DecidableEq V]

def Step2.swap (d : Step2 V) (u : Finset V) := insert d.bud (u.erase d.g)

theorem Step2.swap_card (eq : base d.bud = base d.g)
    (hg : d.g ∈ u) (hb : d.bud ∉ u) (e : ℕ) :
    (part base e (d.swap u)).card = (part base e u).card := by
  unfold part swap
  rw [filter_insert,filter_erase]
  split
  · next ok =>
    have mem : d.g ∈ part base e u := mem_filter.mpr ⟨hg,by rwa [← eq]⟩
    unfold part at mem
    rw [card_insert_of_notMem (fun h => hb (mem_filter.mp (mem_erase.mp h).2).1),
      card_erase_of_mem mem]
    have hp := card_pos.mpr (show (part base e u).Nonempty from ⟨_,mem⟩)
    unfold part at hp
    omega
  · next no =>
    have miss : d.g ∉ part base e u := fun h => no (by rw [eq]; exact (mem_filter.mp h).2)
    unfold part at miss
    rw [erase_eq_of_notMem miss]

/-- Exclusion of g from the old active slots is automatic when g is
among the vertices newly labeled at this step. -/
theorem Model.Append.unused {S : Type} {m : Model S V} {s t : S}
    {new : V → Prop} {xs : List V} {lev : V → ℕ}
    (a : m.Append s t new v xs lev) (g : new d.g) (c : v.Cover u) :
    v.Cover (d.swap u) := by
  intro p x hx
  exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => a.old p x hx (eq.symm ▸ g),c p x hx⟩)

/-- A pool grows no larger on either side. -/
inductive Pool (base : V → Bool) (u : Finset V) : Finset V → Prop
  | start : Pool base u u
  | step {w : Finset V} (d : Step2 V) (prior : Pool base u w)
      (active : d.g ∈ w) (fresh : d.bud ∉ w) (same : base d.bud = base d.g) :
      Pool base u (d.swap w)

theorem Pool.update (past : Pool base u w) (valid : d.Valid base A)
    (hg : d.g ∈ w) (hb : d.bud ∉ w) : Pool base u (d.swap w) :=
  .step d past hg hb (valid.sideB.trans valid.sideG.symm)

theorem Pool.size (past : Pool base u w) (e : ℕ) :
    (part base e w).card = (part base e u).card := by
  induction past with
  | start => rfl
  | @step w d prior hg hb eq ih =>
    exact (Step2.swap_card eq hg hb e).trans ih

open Model.Span

/-- Each bucket address charges a distinct live position of the right
parity. No fixed upper bound on the number of rounds is needed. -/
theorem VL.Good.total_le (g : v.Good base) (c : v.Cover w) (pool : Pool base u w)
    (k e : ℕ) : total k e v.size ≤ (part base e u).card := by
  rw [← pool.size e]
  let f := fun z : Σ _ : ℕ, ℕ => v.read z.1 z.2
  have repr : ∀ z ∈ places k e v.size, ∃ x ∈ part base e w, f z = some x := by
    rintro ⟨p,i⟩ h
    obtain ⟨hp,hi⟩ := mem_sigma.mp h
    have ok : i < (v.bucket p).length := mem_range.mp hi
    have px : v.read p i = some (v.bucket p)[i] := List.getElem?_eq_getElem ok
    have mem := VL.member px
    have pe : p%2 = e := (mem_filter.mp hp).2
    exact ⟨_,mem_filter.mpr ⟨c _ _ mem,by rw [← pe]; exact g.side _ _ mem⟩,px⟩
  have maps : Set.MapsTo f ↑(places k e v.size) ↑((part base e w).image some) := by
    intro z hz
    obtain ⟨x,hx,eq⟩ := repr z hz
    exact mem_image.mpr ⟨x,hx,eq.symm⟩
  have inj : Set.InjOn f ↑(places k e v.size) := by
    rintro ⟨p,i⟩ a ⟨q,j⟩ b eq
    obtain ⟨x,_,ex⟩ := repr _ a
    obtain ⟨rfl,rfl⟩ : p = q ∧ i = j := g.injective ex (eq.symm.trans ex)
    rfl
  have bound := (card_le_card_of_injOn f maps inj).trans card_image_le
  simpa [places,total] using bound

end UMP.HI
