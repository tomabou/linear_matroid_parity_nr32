import UMP.HIPivotSparse
import UMP.HIPivotContact

/-! # Sparse write lists including the newly created tip

The long side needs the new tip and the old external neighbours of g.
The short side needs at most three names, including the retiring one.
The statement is entrywise, so it covers cancellations, deletions and
old cells which would not be used by the next active chart.
-/
namespace UMP.HI.Step2
variable {V F : Type} [Field F] {base : V → Bool} {A : V → V → F}
    {d : Step2 V} {x y a b : V}

def Outside (d : Step2 V) (A : V → V → F) (x : V) : Prop :=
  d.inside x = false ∧ Adj A d.g x

def Band (d : Step2 V) (A : V → V → F) (a b x y : V) : Prop :=
  (x = d.tip ∨ d.Outside A x) ∧ (y = d.bud ∨ y = a ∨ y = b)

theorem Band.side (g : d.Band A a b x y) (ok : d.Valid base A) :
    base x = d.tipRow := by
  rcases g.1 with e|out
  · exact e ▸ ok.sideT
  have ne := ok.bip.flip out.2
  rw [ok.sideG] at ne
  cases h : base x <;> cases k : d.tipRow <;> simp_all

variable [DecidableEq V]

private theorem Two.fresh (two : d.Two A a b) (ok : d.Valid base A) (hx : ¬d.old x)
    (edge : Adj (d.after A) x y) : d.Band A a b x y ∨ d.Band A a b y x := by
  have notSelf : x ≠ y := fun e => ok.preserved.flip edge (congrArg base e)
  simp only [old,not_and_or,not_not] at hx
  rcases hx with rfl | rfl
  · right
    refine ⟨?_,.inl rfl⟩
    by_cases eq : y = d.tip
    · exact .inl eq
    exact .inr ((ok.bud ⟨Ne.symm notSelf,eq⟩).mp edge)
  · left
    refine ⟨.inl rfl,?_⟩
    by_cases eq : y = d.bud
    · exact .inl eq
    have hy : d.old y := ⟨eq,Ne.symm notSelf⟩
    obtain ⟨inside,adj⟩ := (ok.tip hy).mp edge
    exact .inr (two y hy inside adj.symm)

theorem Two.band (two : d.Two A a b) (ok : d.Valid base A)
    (diff : d.after A x y ≠ A x y) :
    if d.tipRow then d.Band A a b x y else d.Band A a b y x := by
  have side : base x = true ∧ base y = false := by
    by_cases nz : A x y ≠ 0
    · exact ok.bip _ _ nz
    exact ok.preserved _ _ (by rwa [not_not.mp nz] at diff)
  have cases' : d.Band A a b x y ∨ d.Band A a b y x := by
    by_cases hx : d.old x
    · by_cases hy : d.old y
      · rcases changed hx hy diff with h|h
        · exact .inr ⟨.inr ⟨h.2.1,h.2.2.2⟩,.inr (two x hx h.1 h.2.2.1)⟩
        · exact .inl ⟨.inr ⟨h.2.1,h.2.2.2⟩,.inr (two y hy h.1 h.2.2.1)⟩
      have zero : A x y = 0 := by
        by_contra nz
        exact hy (ok.old_of_adj (.inr nz))
      exact (two.fresh ok hy (.inr (zero ▸ diff : d.after A x y ≠ 0))).symm
    have zero : A x y = 0 := by
      by_contra nz
      exact hx (ok.old_of_adj (.inl nz))
    exact two.fresh ok hx (.inl (zero ▸ diff : d.after A x y ≠ 0))
  split
  · next e => exact cases'.resolve_right (fun h => by
      have := h.side ok
      simp [side.2,e] at this)
  · next e => exact cases'.resolve_left (fun h => e ((h.side ok).symm.trans side.1))

end UMP.HI.Step2
