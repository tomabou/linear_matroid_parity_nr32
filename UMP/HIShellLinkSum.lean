import UMP.HIShellLinkScan

/-! # Evaluate every masked response from the surviving crossing entries -/

namespace UMP.Shell.Contact
open Finset Matrix

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    {M : Matrix I I F} {R C X : Finset I} {p : I} {σ : Equiv.Perm I}

variable [DecidableEq F]

def weight (M : Matrix I I F) (R C : Finset I) (σ : Equiv.Perm I) (p : I) (e : I × I) :=
  Restore.slotCofactor (inside M R σ).transpose p e.1 *
    (M e.1 e.2 * Restore.slotCofactor (outside M R C σ) p e.2)

theorem Decomposes.sum_marked (h : Decomposes M R C X σ p) (sub : X ⊆ R)
    (Z : Matrix I I F) :
    (mark M R C Z).det = ∑ e ∈ contacts M R C X σ p, Z e.1 e.2 * weight M R C σ p e := by
  have reduce : ∑ e ∈ contacts M R C X σ p, Z e.1 e.2 * weight M R C σ p e =
      ∑ e ∈ X ×ˢ Cᶜ, Z e.1 e.2 * weight M R C σ p e := by
    apply sum_subset (filter_subset _ _)
    rintro ⟨i,j⟩ m out
    obtain ⟨mx,ny⟩ := mem_product.mp m
    have zero := not_ne_iff.mp (fun nz => out ((h.scan_iff sub i j).mpr
      ⟨mx,mem_compl.mp ny,nz⟩))
    rw [h.isolated sub mx (mem_compl.mp ny)] at zero
    exact mul_eq_zero_of_right _ zero
  rw [reduce,sum_product,h.marked]
  let B := inside M R σ
  let D := outside M R C σ
  change (∑ i, terminal B p X i * ∑ j ∈ Cᶜ,
    mark M R C Z i j * Restore.slotCofactor D p j) = _
  simp only [terminal_apply,ite_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  simp [mark,sub hx,mem_compl.mp hy,coefficient_slot,weight,B,D]
  ring

theorem Decomposes.sum (h : Decomposes M R C X σ p) (sub : X ⊆ R) :
    M.det = ∑ e ∈ contacts M R C X σ p, weight M R C σ p e := by
  let Z : Matrix I I F := Matrix.of fun _ _ => 1
  have eq : mark M R C Z = M := by ext; simp [Z,mark]
  simpa only [eq,Z,of_apply,one_mul] using h.sum_marked sub Z

theorem Decomposes.sum_isolated (h : Decomposes M R C X σ p) (sub : X ⊆ R) :
    M.det = ∑ e ∈ contacts M R C X σ p, (mark M R C (isolate F e.1 e.2)).det := by
  rw [h.sum sub]
  refine sum_congr rfl ?_
  rintro ⟨i,j⟩ m
  obtain ⟨mx,ny,_⟩ := (h.scan_iff sub i j).mp m
  exact (h.isolated sub mx ny).symm

theorem Decomposes.singleton (h : Decomposes M R C X σ p) (sub : X ⊆ R)
    (one : (contacts M R C X σ p).card = 1) : M.det ≠ 0 := by
  obtain ⟨⟨i,j⟩,eq⟩ := card_eq_one.mp one
  obtain ⟨_,_,nz⟩ := (h.scan_iff sub i j).mp (by rw [eq]; simp)
  rw [h.sum_isolated sub,eq,sum_singleton]
  exact nz

end UMP.Shell.Contact
