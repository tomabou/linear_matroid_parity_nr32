import UMP.HIPeelKernel
import UMP.FrozenPartial

/-! # Exact elimination of a selected family in the rectangular kernel test

Only the two finite sets of active coordinates are needed. In particular,
the statement also applies after restricting columns to the support of a
kernel vector. -/

namespace UMP.HI.Peel
open Frozen Finset
variable {V F : Type} [DecidableEq V] [Field F] {B : V → V → F}
    {R C : Finset V} {p : Pivot V} {ps : List (Pivot V)}

omit [DecidableEq V] in
private theorem schur_sum (f : V → F) (x : V) :
    ∑ y ∈ C, f y * p.eliminate B x y =
    ∑ y ∈ C, f y * B x y -
      (B x p.col * (B p.row p.col)⁻¹) * ∑ y ∈ C, f y * B p.row y := by
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  unfold Pivot.eliminate
  ring

theorem free_pivot (nz : B p.row p.col ≠ 0) (hr : p.row ∈ R) (hc : p.col ∈ C) :
    Free B R C ↔ Free (p.eliminate B) (R.erase p.row) (C.erase p.col) := by
  constructor
  · intro h f eq y hy
    let a := ∑ z ∈ C.erase p.col, f z * B p.row z
    let g := fun z => if z = p.col then -a * (B p.row p.col)⁻¹ else f z
    have e (x) (hx : x ∈ R) : ∑ z ∈ C, g z * B x z = 0 := by
      rw [← add_sum_erase _ _ hc]
      have away :
          ∑ z ∈ C.erase p.col, g z * B x z = ∑ z ∈ C.erase p.col, f z * B x z :=
        sum_congr rfl fun z hz => by simp only [g,ite_eq_right (mem_erase.mp hz).1]
      rw [away,show g p.col = -a * (B p.row p.col)⁻¹ by simp [g]]
      by_cases same : x = p.row
      · subst x
        rw [mul_assoc,inv_mul_cancel₀ nz,mul_one]
        exact neg_add_cancel a
      have ex := eq x (mem_erase.mpr ⟨same,hx⟩)
      rw [schur_sum] at ex
      change _ - _ * a = 0 at ex
      rw [sub_eq_zero.mp ex]
      ring
    simpa only [g,ite_eq_right (mem_erase.mp hy).1] using h g e y (mem_erase.mp hy).2
  · intro h f eq
    have e (x) (hx : x ∈ R.erase p.row) :
        ∑ z ∈ C.erase p.col, f z * p.eliminate B x z = 0 := by
      have gone : p.eliminate B x p.col = 0 := by
        rw [Pivot.eliminate,mul_assoc,inv_mul_cancel₀ nz,mul_one,sub_self]
      have all := schur_sum (C := C) (B := B) (p := p) f x
      rw [eq x (mem_erase.mp hx).2,eq p.row hr,mul_zero,sub_zero,
        ← add_sum_erase _ _ hc,gone,mul_zero,zero_add] at all
      exact all
    have zero := h f e
    intro y hy
    by_cases same : y = p.col
    · subst y
      have diag := eq _ hr
      rw [sum_eq_single_of_mem p.col hc (fun z mz ne => by
        rw [zero z (mem_erase.mpr ⟨ne,mz⟩),zero_mul])] at diag
      exact (mul_eq_zero.mp diag).resolve_right nz
    exact zero _ (mem_erase.mpr ⟨same,hy⟩)

theorem free_run (rev : Pivot.Reverse B ps)
    (rows : (ps.map Pivot.row).Nodup) (cols : (ps.map Pivot.col).Nodup)
    (inside : ∀ q ∈ ps, q.row ∈ R ∧ q.col ∈ C) :
    Free B R C ↔ Free (Pivot.run B ps)
      (R \ (ps.map Pivot.row).toFinset) (C \ (ps.map Pivot.col).toFinset) := by
  induction ps generalizing B R C with
  | nil => simp [Pivot.run]
  | cons p ps ih =>
    obtain ⟨hr,hc⟩ := inside p List.mem_cons_self
    simp only [List.map_cons,List.nodup_cons] at rows cols
    have sub (q) (m : q ∈ ps) : q.row ∈ R.erase p.row ∧ q.col ∈ C.erase p.col := by
      obtain ⟨a,b⟩ := inside q (List.mem_cons_of_mem _ m)
      exact ⟨mem_erase.mpr ⟨fun he => rows.1 (List.mem_map.mpr ⟨q,m,he⟩),a⟩,
        mem_erase.mpr ⟨fun he => cols.1 (List.mem_map.mpr ⟨q,m,he⟩),b⟩⟩
    rw [free_pivot rev.1 hr hc,ih (rev.2.2.transfer rev.2.1) rows.2 cols.2 sub,
      Pivot.run,List.map_cons,List.map_cons,List.toFinset_cons,List.toFinset_cons]
    apply iff_of_eq; congr 1 <;> ext z <;> simp [and_assoc,and_comm,and_left_comm]

end UMP.HI.Peel
