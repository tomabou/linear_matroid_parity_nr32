import UMP.CoverDirection

/-!
# Invertible blocks act by permutations of directions

An adjugate gives the inverse projective map without a determinant
division. Replacing either guard by its normalized representative
preserves all homogeneous constraints.
-/

namespace UMP.Cover.Lines

variable {F : Type} [Field F]

def adj (B : Block F) : Block F := ⟨B.d,-B.b,-B.c,B.a⟩

theorem act_nz (B : Block F) (h : B.a*B.d ≠ B.b*B.c)
    {v : F × F} (hv : NZ v) : NZ (act B v) := by
  by_contra hn
  simp only [NZ,act,not_or,not_not] at hn
  have hd : B.a*B.d-B.b*B.c ≠ 0 := sub_ne_zero.mpr h
  rcases hv with h1 | h2
  · apply mul_ne_zero hd h1
    linear_combination B.d * hn.1 - B.b * hn.2
  · apply mul_ne_zero hd h2
    linear_combination B.a * hn.2 - B.c * hn.1

theorem adj_aligned (B : Block F) (v w : F × F) :
    Aligned v (act B w) ↔ Aligned w (act (adj B) v) := by
  simp only [Aligned,act,adj]
  constructor <;> intro e <;> linear_combination -e

variable [DecidableEq F]

private theorem inverse_iff (B : Block F) (h : B.a*B.d ≠ B.b*B.c)
    (x y : Dir F) :
    x = norm (act B (vec y)) ↔ y = norm (act (adj B) (vec x)) := by
  have ha : (adj B).a*(adj B).d ≠ (adj B).b*(adj B).c := by
    simpa [adj,mul_comm] using h
  rw [← norm_iff (act_nz B h (vec_nz y)) x,← norm_iff (act_nz _ ha (vec_nz x)) y]
  exact adj_aligned B _ _

/-- A computable permutation of the projective line. -/
def perm (B : Block F) (h : B.a*B.d ≠ B.b*B.c) : Equiv.Perm (Dir F) where
  toFun y := norm (act B (vec y))
  invFun x := norm (act (adj B) (vec x))
  left_inv y := ((inverse_iff B h _ y).mp rfl).symm
  right_inv x := ((inverse_iff B h x _).mpr rfl).symm

theorem perm_iff (B : Block F) (h : B.a*B.d ≠ B.b*B.c) (x y : Dir F) :
    Aligned (vec x) (act B (vec y)) ↔ x = perm B h y :=
  norm_iff (act_nz B h (vec_nz y)) x

private theorem scale {w : F × F} (hw : NZ w) :
    ∃ c : F, c ≠ 0 ∧ w.1 = c*(vec (norm w)).1 ∧ w.2 = c*(vec (norm w)).2 := by
  by_cases h : w.1 = 0
  · exact ⟨w.2,hw.resolve_left (not_not.mpr h),by simp [norm,h,vec],by simp [norm,h,vec]⟩
  · exact ⟨w.1,h,by simp [norm,h,vec],by simp [norm,h,vec]; rw [mul_comm,div_mul_cancel₀ _ h]⟩

theorem row_norm_iff (a b : F) {w : F × F} (hw : NZ w) :
    a*(vec (norm w)).1 + b*(vec (norm w)).2 = 0 ↔ a*w.1 + b*w.2 = 0 := by
  obtain ⟨c,hc,h1,h2⟩ := scale hw
  rw [show a*w.1 + b*w.2 = c*(a*(vec (norm w)).1 + b*(vec (norm w)).2) by
    rw [h1,h2]; ring]
  rw [mul_eq_zero,or_iff_right hc]

theorem act_norm_iff {v w : F × F} (B : Block F) (hv : NZ v) (hw : NZ w) :
    Aligned (vec (norm v)) (act B (vec (norm w))) ↔ Aligned v (act B w) := by
  obtain ⟨c,hc,h1,h2⟩ := scale hv
  obtain ⟨d,hd,h3,h4⟩ := scale hw
  let u := vec (norm v)
  let t := vec (norm w)
  have e : v.1*(act B w).2 - v.2*(act B w).1 =
      c*d * (u.1*(act B t).2 - u.2*(act B t).1) := by
    simp only [act,u,t]
    rw [h1,h2,h3,h4]
    ring
  unfold Aligned
  rw [← sub_eq_zero,← sub_eq_zero (a := v.1*(act B w).2),e,
    mul_eq_zero,or_iff_right (mul_ne_zero hc hd)]

end UMP.Cover.Lines
