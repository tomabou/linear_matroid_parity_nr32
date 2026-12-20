import UMP.CoverVector

/-!
# Directions and singular two-by-two constraints

A direction is either the vertical line or a finite slope. A nonzero
singular block has one image direction and one kernel direction. Its
constraint is satisfied exactly when the left direction is the image
or the right direction is the kernel. A zero block imposes no condition.
-/

namespace UMP.Cover.Lines

abbrev Dir (F : Type) := Option F

variable {F : Type} [Field F]

def vec : Dir F → F × F
  | none => (0,1)
  | some a => (1,a)

theorem vec_nz (d : Dir F) : NZ (vec d) := by
  cases d <;> simp [NZ,vec]

variable [DecidableEq F]

def norm (v : F × F) : Dir F :=
  if v.1 = 0 then none else some (v.2 / v.1)

theorem norm_aligned (v : F × F) : Aligned (vec (norm v)) v := by
  by_cases h : v.1 = 0
  · simp [Aligned,norm,h,vec]
  · simp [Aligned,norm,h,vec]

theorem norm_iff {v : F × F} (hv : NZ v) (d : Dir F) :
    Aligned (vec d) v ↔ d = norm v := by
  by_cases h : v.1 = 0
  · have hg : v.2 ≠ 0 := hv.resolve_left (not_not.mpr h)
    cases d <;> simp [Aligned,norm,h,hg,vec]
  · cases d with
    | none => simp [Aligned,norm,Ne.symm h,h,vec]
    | some a =>
      simp only [Aligned,norm,h,ite_false,vec,one_mul,Option.some.injEq]
      rw [eq_div_iff h,eq_comm]

@[simp] theorem norm_vec (d : Dir F) : norm (vec d) = d := by
  cases d <;> simp [norm,vec]

/-- A nonzero row forces its kernel direction. -/
def force (a b : F) : Option (Dir F) :=
  if a = 0 ∧ b = 0 then none else some (norm (b,-a))

private theorem row_iff {a b : F} (h : ¬ (a = 0 ∧ b = 0)) (y : Dir F) :
    a*(vec y).1 + b*(vec y).2 = 0 ↔ y = norm (b,-a) := by
  have hn : NZ (b,-a) := by
    by_cases ha : a = 0
    · exact Or.inl fun hb => h ⟨ha,hb⟩
    · exact Or.inr (neg_ne_zero.mpr ha)
  rw [← norm_iff hn y]
  change _ ↔ (vec y).1 * -a = (vec y).2 * b
  constructor <;> intro he <;> linear_combination -he

theorem force_iff (a b : F) (y : Dir F) :
    a*(vec y).1 + b*(vec y).2 = 0 ↔ match force a b with
      | none => True
      | some q => y = q := by
  by_cases h : a = 0 ∧ b = 0
  · simp [force,h.1,h.2]
  · rw [force,ite_eq_right h]
    exact row_iff h y

/-- Choose a nonzero column for the image and a nonzero row for the
kernel. If the first row vanishes the image must be vertical. -/
def reduce (B : Block F) : Option (Dir F × Dir F) :=
  if B.a = 0 then
    if B.b = 0 then (force B.c B.d).map (fun q => (none,q))
    else some (norm (B.b,B.d),norm (B.b,-B.a))
  else some (norm (B.a,B.c),norm (B.b,-B.a))

omit [DecidableEq F] in
private theorem factor {a x y z : F} (ha : a ≠ 0) (h : a*x = y*z) :
    x = 0 ↔ y = 0 ∨ z = 0 := by
  rw [← mul_eq_zero,h.symm,mul_eq_zero,or_iff_right ha]

theorem reduce_spec {B : Block F} (h : B.a*B.d = B.b*B.c) (x y : Dir F) :
    Aligned (vec x) (act B (vec y)) ↔ match reduce B with
      | none => True
      | some (p,q) => x = p ∨ y = q := by
  by_cases ha : B.a = 0
  · by_cases hb : B.b = 0
    · have hx : (vec x).1 = 0 ↔ x = none := by cases x <;> simp [vec]
      simp only [reduce,ha,hb,ite_true,Aligned,act,zero_mul,add_zero,mul_zero,mul_eq_zero,
        hx,force_iff B.c B.d y]
      cases force B.c B.d <;> simp
    · rw [reduce,ite_eq_left ha,ite_eq_right hb]
      change _ ↔ x = norm (B.b,B.d) ∨ y = norm (B.b,-B.a)
      rw [← norm_iff (show NZ (B.b,B.d) from Or.inl hb) x,
        ← row_iff (show ¬ (B.a = 0 ∧ B.b = 0) from fun e => hb e.2) y]
      simp only [Aligned,act]
      rw [← sub_eq_zero,← sub_eq_zero (a := (vec x).1 * B.d)]
      apply factor hb
      linear_combination -((vec x).1 * (vec y).1) * h
  · rw [reduce,ite_eq_right ha]
    change _ ↔ x = norm (B.a,B.c) ∨ y = norm (B.b,-B.a)
    rw [← norm_iff (show NZ (B.a,B.c) from Or.inl ha) x,
      ← row_iff (show ¬ (B.a = 0 ∧ B.b = 0) from fun e => ha e.1) y]
    simp only [Aligned,act]
    rw [← sub_eq_zero,← sub_eq_zero (a := (vec x).1 * B.c)]
    apply factor ha
    linear_combination (vec x).1 * (vec y).2 * h

end UMP.Cover.Lines
