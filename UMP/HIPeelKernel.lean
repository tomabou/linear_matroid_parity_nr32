import UMP.HIPeel

/-! # Peeling preserves and reflects column independence -/

namespace UMP.HI.Peel
open Finset Matrix
variable {V F ι : Type} [DecidableEq V] [Field F] {B : V → V → F}
    {R C S : Finset V}

def Free (B : V → V → F) (R C : Finset V) : Prop :=
  ∀ f : V → F, (∀ x ∈ R, ∑ y ∈ C, f y * B x y = 0) → ∀ y ∈ C, f y = 0

theorem Free.subset (h : Free B R C) (sub : S ⊆ C) : Free B R S := by
  intro f eq y hy
  let g := fun z => if z ∈ S then f z else 0
  have e (x) (hx : x ∈ R) : ∑ z ∈ C, g z * B x z = 0 := by
    rw [← sum_subset sub (fun z _ out => by simp [g,out])]
    exact (sum_congr rfl (fun z hz => by rw [show g z = f z by simp [g,hz]])).trans (eq x hx)
  simpa [g,hy] using h g e y (sub hy)

theorem free_iff [Fintype ι] (u : ι → V) (hu : univ.image u = R) :
    Free B R C ↔ LinearIndepOn F (fun y => fun i => B (u i) y) C := by
  rw [linearIndepOn_finset_iff]
  subst R
  constructor
  · intro h f e
    apply h f
    rintro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simpa [Finset.sum_apply] using congrFun e i
  · intro h f e
    apply h f
    funext i
    simpa [Finset.sum_apply] using e _ (mem_image_of_mem _ (mem_univ i))

variable [DecidableEq F]

theorem kernel_closed {f : V → F}
    (eq : ∀ x ∈ R, ∑ y ∈ C, f y * B x y = 0) :
    Closed B R (C.filter fun z => f z ≠ 0) := by
  intro y hy x hx adj
  obtain ⟨mem,ny⟩ := mem_filter.mp hy
  by_contra! bad
  have zero (z : V) (hz : z ∈ C) (ne : z ≠ y) : f z * B x z = 0 := by
    by_cases z0 : f z = 0
    · rw [z0,zero_mul]
    · rw [bad z (mem_filter.mpr ⟨hz,z0⟩) ne,mul_zero]
  have e := eq x hx
  rw [sum_eq_single_of_mem y mem zero] at e
  exact mul_ne_zero ny adj e

theorem free_rest : Free B R (rest B R C) ↔ Free B R C := by
  obtain ⟨sub,_,greatest⟩ := rest_spec B R C
  refine ⟨?_,fun h => h.subset sub⟩
  intro h f eq
  have keep := greatest _ (filter_subset _ _) (kernel_closed eq)
  have out (y) (hy : y ∈ C) (miss : y ∉ rest B R C) : f y = 0 := by
    by_contra ne
    exact miss (keep (mem_filter.mpr ⟨hy,ne⟩))
  have hz := h f (fun x hx => by
    rw [sum_subset sub (fun z mem n => by rw [out z mem n,zero_mul])]
    exact eq x hx)
  intro y hy
  by_cases mem : y ∈ rest B R C
  · exact hz _ mem
  · exact out _ hy mem

omit [DecidableEq F] in
theorem free_minor [Fintype ι] [DecidableEq ι] (L : Frozen.Selection V ι) :
    Free B (univ.image L.row) (univ.image L.col) ↔ (L.minor B).det ≠ 0 := by
  rw [free_iff L.row rfl,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  rw [Finset.coe_image,Finset.coe_univ,Set.image_univ,linearIndepOn_range_iff L.col_injective]
  rfl

end UMP.HI.Peel
