import UMP.HIShellSurface

/-! # No extra oracle for linear tests at an alternating boundary -/
namespace UMP.HI.Face.Stair
open Finset Matrix Shell.Chain Sum
variable {I E F : Type} {n r : ℕ} [Field F] [AddCommGroup E] [Module F E]

structure Law (B : Table I E F r) : Prop where
  skew : ∀ a b, B a b = -B b a
  diag : ∀ a, B a a = 0
  rows : ∃ L : I → ℕ → Coord I E r → E →ₗ[F] F,
    ∀ i j u z, B (inr (inl (i,j,z))) u = L i j u z

variable {B : Table I E F r}

theorem Law.alt (law : Law B) {J : Type} [Fintype J] (a : J → Coord I E r) :
    Alt (B.submatrix a a) := by
  intro v
  simp only [dotProduct,mulVec,submatrix_apply,Finset.mul_sum]
  rw [← sum_product']
  refine sum_involution (fun ij _ => Prod.swap ij) ?_ ?_ (by simp) (by simp)
  · rintro ⟨i,j⟩ _
    dsimp
    rw [law.skew (a i) (a j)]
    ring
  · rintro ⟨i,j⟩ _ nz e
    have h : j = i := congrArg Prod.fst e
    simp [h,law.diag] at nz

variable [DecidableEq I] [Fintype I] (x : I → Selection n → E) (g : Fin n → I)
    (h : I → ℕ) (D : Finset (Fin r))

omit [AddCommGroup E] in
theorem site_fixed (Q R : Selection n) {i : I} (hi : 0 < h i)
    (sub : R ⊆ block g i) (j : Ends h D) (ne : j ≠ top D i hi) :
    site x g h D (patch g Q i R) j = site x g h D Q j := by
  obtain ⟨u,hu⟩ := j
  rcases u with a|(a|d)
  · rfl
  · have diff : a.1 ≠ i := by
      obtain ⟨b,l⟩ := a
      intro e
      change b = i at e
      subst b
      have last := (last_iff h D _).mp hu
      change l.val + 1 = h i at last
      apply ne
      apply Subtype.ext
      exact congrArg (fun f : Fin (h i) => inr (inl (⟨i,f⟩ : Slots h)))
        (Fin.ext (show l.val = h i - 1 by omega))
    simp only [site,part_other g _ diff sub]
  · rfl

def Reads (B : Table I E F r) (d : ℕ) (ok : Selection n → Prop) : Prop :=
  ∀ (Q : Selection n), Q.card = d → ∀ l : I → ℕ, size g Q = l →
    (ok Q ↔ (boundary B x g l D Q).det ≠ 0)

theorem tests_of_surface {ok : Selection n → Prop} {d : ℕ}
    (law : Law B) (data : Reads x g D B d ok) : Tests g x F d ok := by
  intro Q num good i hi
  let l := size g Q
  let p := top D i hi
  let M := boundary B x g l D Q
  have old : M.det ≠ 0 := (data Q num l rfl).mp good
  let z := M⁻¹ *ᵥ Pi.single p 1
  have zp : z p = 0 := by
    have eq : M *ᵥ z = Pi.single p 1 := by
      unfold z
      rw [mulVec_mulVec,mul_nonsing_inv M (isUnit_iff_ne_zero.mpr old),one_mulVec]
    have a : Alt M := law.alt _
    simpa only [eq,dotProduct_single_one] using a z
  obtain ⟨L,lin⟩ := law.rows
  let test : E →ₗ[F] F := ∑ j : Ends l D, z j • L i (l i - 1) (site x g l D Q j)
  refine ⟨test,?_⟩
  intro R sub len
  have heights : size g (patch g Q i R) = l := by
    funext j
    by_cases e : j = i
    · subst j; rw [size,part_self g _ i sub,len]
    · rw [size,part_other g _ e sub]; rfl
  have num' : (patch g Q i R).card = d := by
    rw [← volume g,heights,← num,← volume g Q]
  have same := site_fixed x g l D Q R hi sub
  let N := boundary B x g l D (patch g Q i R)
  have off (a b : Ends l D) (ha : a ≠ p) (hb : b ≠ p) : N a b = M a b := by
    simp only [N,M,boundary,submatrix_apply,same _ ha,same _ hb]
  have val : N p ⬝ᵥ z = test (x i R) := by
    unfold test
    rw [LinearMap.sum_apply]
    apply sum_congr rfl
    intro j _
    rw [LinearMap.smul_apply,smul_eq_mul,mul_comm (z j)]
    by_cases e : j = p
    · rw [e,zp,mul_zero,mul_zero]
    change B (inr (inl (i,l i - 1,x i (part g (patch g Q i R) i))))
      (site x g l D (patch g Q i R) j) * z j = _
    rw [part_self g _ i sub,same j e,lin]
  rw [data _ num' l heights]
  change N.det ≠ 0 ↔ _
  rw [port (M := M) (B := N) p old (law.alt _) (law.alt _) off]
  exact not_congr (iff_of_eq (congrArg (· = 0) val))

end UMP.HI.Face.Stair
