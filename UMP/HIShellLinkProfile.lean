import UMP.HIShellLinkSide
import UMP.FrozenExposure

/-! # From the cut profile of a matching to the cofactor interface -/

namespace UMP.Shell.Contact
open Finset Matrix

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    {M : Matrix I I F} {R C X : Finset I} {p : I} {σ : Equiv.Perm I}

open Frozen

variable {V : Type} [DecidableEq V] {H : Finset V}
    {base : V → Bool} {L : Frozen.Selection V I} {A : V → V → F}
    {good : V → Prop} [DecidablePred good] {a : ℤ}

omit [DecidableEq I] in
theorem oriented_cut
    (row : ∀ i, base (L.row i) = true)
    (col : ∀ i, base (L.col i) = false)
    (profile : ∀ τ : Equiv.Perm I, (∀ e ∈ L.edges τ, A e.1 e.2 ≠ 0) →
      (∃! e, e ∈ L.edges τ ∧ Cross H e) ∧
      ∀ e ∈ L.edges τ, Cross H e → good (exposed H e) ∧
        a = (if base (exposed H e) then 1 else -1)) :
    let b := decide (a = 1)
    let u := axis b L.row L.col
    let v := axis b L.col L.row
    Exits (face b (L.minor A)) (slots H u) (slots H v) (offered H u good) := by
  intro b u v
  apply orient_exits
  intro τ nz
  have ne : ∀ e ∈ L.edges τ, A e.1 e.2 ≠ 0 := by
    rintro e m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact nz i
  obtain ⟨⟨e,⟨mem,cr⟩,uniq⟩,out⟩ := profile _ ne
  obtain ⟨q,_,rfl⟩ := mem_image.mp mem
  apply orient (q := q)
  · intro k diff
    by_contra cross
    exact diff (L.edge_inj τ (uniq (L.edge τ k)
      ⟨mem_image_of_mem _ (mem_univ _),cross⟩))
  · obtain ⟨ok,sgn⟩ := out _ mem cr
    change ¬ (L.row (τ q) ∈ H ↔ L.col q ∈ H) at cr
    by_cases m : L.row (τ q) ∈ H
    · have n : L.col q ∉ H := fun h => cr (iff_of_true m h)
      simp only [exposed,Frozen.Selection.edge,m,↓reduceIte,row] at ok sgn
      simp [b,sgn,m,n,ok]
    · have n : L.col q ∈ H := by_contra fun h => cr (iff_of_false m h)
      simp only [exposed,Frozen.Selection.edge,m,↓reduceIte,col,Bool.false_eq_true] at ok sgn
      simp [b,sgn,m,n,ok]

end UMP.Shell.Contact
