import UMP.HIShellLinkResult

/-! # A crossing witness scan using the two stored cofactor vectors

This scan tests whether a crossing *can* contribute. Even a nonempty
scan need not certify an unmarked determinant, because different
contributions can cancel.
-/

namespace UMP.Shell.Contact
open Finset Matrix

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    {M : Matrix I I F} {R C X : Finset I} {p : I} {σ : Equiv.Perm I}

def isolate (F : Type) [Field F] (x y : I) : Matrix I I F :=
  Matrix.of fun i j => if i = x ∧ j = y then 1 else 0

theorem Decomposes.isolated (h : Decomposes M R C X σ p) (sub : X ⊆ R)
    {x y : I} (mx : x ∈ X) (ny : y ∉ C) :
    (mark M R C (isolate F x y)).det =
      Restore.slotCofactor (inside M R σ).transpose p x *
        (M x y * Restore.slotCofactor (outside M R C σ) p y) := by
  rw [h.marked]
  let B := inside M R σ
  let D := outside M R C σ
  change (∑ i, terminal B p X i * ∑ j ∈ Cᶜ,
    mark M R C (isolate F x y) i j * Restore.slotCofactor D p j) = _
  rw [sum_eq_single_of_mem x (mem_univ x)]
  · rw [sum_eq_single_of_mem y (mem_compl.mpr ny)]
    · simp [terminal_apply,mx,coefficient_slot,mark,isolate,sub mx,ny,B,D]
    · intro j mj ne
      simp [mark,isolate,sub mx,mem_compl.mp mj,ne]
  · intro i _ ne
    by_cases m : i ∈ X
    · refine mul_eq_zero_of_right _ (sum_eq_zero fun j mj => ?_)
      simp [mark,isolate,ne,sub m,mem_compl.mp mj]
    · simp [terminal_apply,m]

variable [DecidableEq F]

def scan (M : Matrix I I F) (X C : Finset I) (a b : I → F) : Finset (I × I) :=
  (X ×ˢ Cᶜ).filter fun e => a e.1 ≠ 0 ∧ M e.1 e.2 ≠ 0 ∧ b e.2 ≠ 0

def contacts (M : Matrix I I F) (R C X : Finset I) (σ : Equiv.Perm I) (p : I) :=
  scan M X C (Restore.slotCofactor (inside M R σ).transpose p)
    (Restore.slotCofactor (outside M R C σ) p)

theorem Decomposes.scan_iff (h : Decomposes M R C X σ p) (sub : X ⊆ R)
    (x y : I) :
    (x,y) ∈ contacts M R C X σ p ↔ x ∈ X ∧ y ∉ C ∧
      (mark M R C (isolate F x y)).det ≠ 0 := by
  by_cases mx : x ∈ X
  · by_cases ny : y ∉ C
    · simp [h.isolated sub mx ny,contacts,scan,mx,ny]
    · simp [contacts,scan,ny]
  · simp [contacts,scan,mx]

theorem Decomposes.nonempty (h : Decomposes M R C X σ p) (sub : X ⊆ R) :
    (contacts M R C X σ p).Nonempty ↔ ∃ Z, (mark M R C Z).det ≠ 0 := by
  constructor
  · rintro ⟨⟨x,y⟩,m⟩
    exact ⟨isolate F x y,((h.scan_iff sub x y).mp m).2.2⟩
  · rintro ⟨Z,nz⟩
    rw [h.marked] at nz
    obtain ⟨x,m,y,n,k,a,b⟩ := query_witness nz
    have e : M x y ≠ 0 := fun z => k (by simp [mark,z])
    exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨m,mem_compl.mpr n⟩,a,e,b⟩⟩

end UMP.Shell.Contact
