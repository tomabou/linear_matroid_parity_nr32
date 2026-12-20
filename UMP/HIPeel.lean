import UMP.HIHitMinor

/-! # Removing columns forced by rows with a unique remaining neighbor

The fixed point is the greatest column subset in which every incident
row has at least two neighbors. The computation looks only at support.
-/

namespace UMP.HI.Peel
open Finset
variable {V F : Type} [DecidableEq V] [Zero F] {B : V → V → F}
    {R C S : Finset V} {x y : V} {m : ℕ}

def Closed (B : V → V → F) (R S : Finset V) :=
  ∀ y ∈ S, ∀ x ∈ R, B x y ≠ 0 → ∃ z ∈ S, z ≠ y ∧ B x z ≠ 0

variable [DecidableEq F]

def trim (B : V → V → F) (R C : Finset V) :=
  C.filter fun y => ∀ x ∈ R, B x y ≠ 0 → ∃ z ∈ C, z ≠ y ∧ B x z ≠ 0

def loop (B : V → V → F) (R : Finset V) : ℕ → Finset V → Finset V
  | 0,C => C
  | m+1,C =>
    let D := trim B R C
    if D = C then C else loop B R m D

def rest (B : V → V → F) (R C : Finset V) := loop B R C.card C

theorem trim_sub : trim B R C ⊆ C := filter_subset _ _

theorem Closed.keep (h : Closed B R S) (sub : S ⊆ C) : S ⊆ trim B R C := by
  intro y hy
  refine mem_filter.mpr ⟨sub hy,?_⟩
  intro x hx adj
  obtain ⟨z,hz,diff,nz⟩ := h y hy x hx adj
  exact ⟨z,sub hz,diff,nz⟩

theorem loop_spec (fuel : C.card ≤ m) :
    loop B R m C ⊆ C ∧ Closed B R (loop B R m C) ∧
    ∀ S ⊆ C, Closed B R S → S ⊆ loop B R m C := by
  induction m generalizing C with
  | zero =>
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero fuel)
    simp [e,loop,Closed]
  | succ m ih =>
    rw [loop]
    split
    · next e =>
      refine ⟨Subset.rfl,?_,fun _ h _ => h⟩
      intro y hy
      have mem : y ∈ trim B R C := by rwa [e]
      exact (mem_filter.mp mem).2
    · next ne =>
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨trim_sub,ne⟩)
      obtain ⟨sub,closed,large⟩ := ih (C := trim B R C) (by omega)
      exact ⟨sub.trans trim_sub,closed,fun S h a => large S (a.keep h) a⟩

theorem rest_spec (B : V → V → F) (R C : Finset V) :
    rest B R C ⊆ C ∧ Closed B R (rest B R C) ∧
    ∀ S ⊆ C, Closed B R S → S ⊆ rest B R C := loop_spec le_rfl

theorem empty_iff : rest B R C = ∅ ↔
    ∀ S ⊆ C, S.Nonempty → ∃ x ∈ R, ∃! y, y ∈ S ∧ B x y ≠ 0 := by
  obtain ⟨sub,closed,maximal⟩ := rest_spec B R C
  constructor
  · intro e S h non
    have bad : ¬ Closed B R S := fun a => non.ne_empty
      (subset_empty.mp (e ▸ maximal S h a))
    unfold Closed at bad
    push Not at bad
    obtain ⟨y,hy,x,hx,nz,alone⟩ := bad
    exact ⟨x,hx,y,⟨hy,nz⟩,fun z hz => by
      by_contra ne
      exact hz.2 (alone z hz.1 ne)⟩
  · intro h
    by_contra ne
    obtain ⟨x,hx,y,⟨hy,nz⟩,uniq⟩ := h _ sub (nonempty_iff_ne_empty.mpr ne)
    obtain ⟨z,hz,diff,hit⟩ := closed y hy x hx nz
    exact diff (uniq z ⟨hz,hit⟩)

end UMP.HI.Peel
