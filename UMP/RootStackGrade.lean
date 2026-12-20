import UMP.RootStackPhase
import UMP.ShellChainMinorGrade

/-!
# Complementary two-row blocks of the true residual

Index the positions of an extension by two slots per grade. The row
grades are increasing and the column grades decreasing. No nonsingularity
is required for the determinant test. The calculation of the update
uses the same positions and works for arbitrary exterior columns.
-/

namespace UMP.Shell.Chain
open Matrix Finset

variable {F I U : Type*} [Field F] {g : U → ℕ} {d a : ℕ}
    {M : Matrix U U F} {f : I → U}

abbrev Order2 (d : ℕ) (I : Type*) := (Fin 2 × Fin (d+1)) ≃ I

def Graded (g : U → ℕ) (f : I → U) (e : Order2 d I) : Prop :=
  ∀ (k : Fin (d+1)) (u : Fin 2), g (f (e (u,k))) = k.val

def slots (f : I → U) (e : Order2 d I) (k : Fin (d+1)) (u : Fin 2) : U :=
  f (e (u,k))

def panel2 (M : Matrix U U F) (f : I → U) (e : Order2 d I) (k : Fin (d+1)) :
    Matrix (Fin 2) (Fin 2) F :=
  M.submatrix (slots f e k) (slots f e k.rev)

variable [Fintype I] [DecidableEq I]

/-- A successful extension always admits the required order, including
when several new choices belong to one shell. -/
theorem Complementary.order2 (h : Complementary d g M) (i j : I → U) (s : Bool → U)
    (pair : ∀ x, g (i x) + g (j x) = d+1) (zero : ∀ v, g (s v) = 0)
    (hn : (M.submatrix (Sum.elim i (Sum.elim j s))
      (Sum.elim i (Sum.elim j s))).det ≠ 0) :
    ∃ e : Order2 d (V I Bool), Graded g (Sum.elim i (Sum.elim j s)) e := by
  let l := Sum.elim i (Sum.elim j s)
  have bound (x : V I Bool) : g (l x) ≤ d := by
    have nz : (M.submatrix l l).det ≠ 0 := hn
    rw [Matrix.det_apply'] at nz
    obtain ⟨σ,_,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
    have ne' : M (l (σ x)) (l x) ≠ 0 := by
      intro hz
      have z : (∏ b, M.submatrix l l (σ b) b) = 0 := prod_eq_zero (mem_univ x) hz
      exact ne (by rw [z,mul_zero])
    have := h _ _ ne'
    omega
  let grade (x : V I Bool) : Fin (d+1) := ⟨g (l x),Nat.lt_succ_of_le (bound x)⟩
  have card (k : Fin (d+1)) : Fintype.card {x // grade x = k} = 2 := by
    rw [Fintype.card_subtype]
    simpa [grade,Fin.ext_iff,l] using h.two i j s pair zero hn k.val (by omega)
  let index (k : Fin (d+1)) := (Fintype.equivFinOfCardEq (card k)).symm
  let e := (Equiv.prodComm (Fin 2) (Fin (d+1))).trans
    ((Equiv.sigmaEquivProd _ _).symm.trans
      ((Equiv.sigmaCongrRight index).trans (Equiv.sigmaFiberEquiv grade)))
  refine ⟨e,?_⟩
  intro k u
  exact congrArg Fin.val (index k u).property

variable {e : Order2 d I}

private theorem det_exchange {N : Type*} [Fintype N] [DecidableEq N]
    (B : Matrix I I F) (x y : N ≃ I) :
    (B.submatrix x y).det ≠ 0 ↔ B.det ≠ 0 := by
  change (reindex x.symm y.symm B).det ≠ 0 ↔ _
  rw [det_reindex]
  have nz (u : ℤˣ) : ((u : ℤ) : F) ≠ 0 := by
    exact (u.isUnit.map (Int.castRingHom F)).ne_zero
  exact mul_ne_zero_iff.trans (and_iff_right (nz _))

/-- The determinant criterion also rejects singular candidates. There is
no assumption about existence or uniqueness of matching terms. -/
theorem Complementary.det_iff_panels (h : Complementary d g M) (order : Graded g f e) :
    (M.submatrix f f).det ≠ 0 ↔ ∀ k, (panel2 M f e k).det ≠ 0 := by
  let flip : Order2 d I := (Equiv.prodCongr (Equiv.refl _) Fin.revPerm).trans e
  have eq : (M.submatrix f f).submatrix e flip = blockDiagonal (panel2 M f e) := by
    ext ⟨u,k⟩ ⟨v,l⟩
    rw [blockDiagonal_apply]
    change M (f (e (u,k))) (f (e (v,l.rev))) = if k = l then panel2 M f e k u v else 0
    by_cases same : k = l
    · subst l
      rw [ite_eq_left rfl]
      rfl
    rw [ite_eq_right same]
    by_contra ne
    have sum := h _ _ ne
    rw [order,order,Fin.val_rev] at sum
    exact same (Fin.ext (by omega))
  rw [← det_exchange _ e flip,eq,det_blockDiagonal,prod_ne_zero_iff]
  simp

theorem Complementary.det_iff_half (h : Complementary (2*a+1) g M)
    {e : Order2 (2*a+1) I} (order : Graded g f e) (skew : ∀ u v, M u v = -M v u) :
    (M.submatrix f f).det ≠ 0 ↔
      ∀ k, k.val ≤ a → (panel2 M f e k).det ≠ 0 := by
  rw [h.det_iff_panels order]
  refine ⟨fun yes k _ => yes k,?_⟩
  intro yes k
  by_cases small : k.val ≤ a
  · exact yes k small
  have eq : panel2 M f e k = -(panel2 M f e k.rev)ᵀ := by
    ext i j
    simp only [panel2,submatrix_apply,Fin.rev_rev]
    exact skew _ _
  rw [eq,det_neg,det_transpose]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (yes k.rev (by rw [Fin.val_rev]; omega))


omit [DecidableEq I] in
/-- Rows of one age see exactly the two columns of the complementary
age in any matrix product, even if a numerical entry there is zero. -/
private theorem product_slice {X Y : Type*}
    (h : Complementary d g M) (order : Graded g f e) (k : Fin (d+1))
    (x : X → U) (hx : ∀ i, g (x i) = k.val) (T : Matrix I Y F) :
    M.submatrix x f * T =
      M.submatrix x (slots f e k.rev) * T.submatrix (fun u => e (u,k.rev)) id := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp e
    (fun z => M.submatrix x f i z * T z j),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [sum_eq_single k.rev]
  · rfl
  · intro l _ ne
    have zero : M (x i) (f (e (u,l))) = 0 := by
      by_contra nz
      have sum := h _ _ nz
      rw [hx,order] at sum
      exact ne (Fin.ext (by rw [Fin.val_rev]; omega))
    simp [zero]
  · simp

theorem Complementary.schur2 {X Y : Type*} (h : Complementary d g M)
    (order : Graded g f e) (hn : (M.submatrix f f).det ≠ 0) (k : Fin (d+1))
    (x : X → U) (y : Y → U) (hx : ∀ i, g (x i) = k.val) :
    (residual M f).submatrix x y =
      M.submatrix x y -
      M.submatrix x (slots f e k.rev) * (panel2 M f e k)⁻¹ * M.submatrix (slots f e k) y := by
  let T := (M.submatrix f f)⁻¹ * M.submatrix f y
  let E := fun u => e (u,k)
  let V := fun u => e (u,k.rev)
  have solved : M.submatrix f f * T = M.submatrix f y :=
    Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn)
  have cut : M.submatrix (slots f e k) f * T = M.submatrix (slots f e k) y := by
    ext u j
    exact congrArg (fun L : Matrix I Y F => L (E u) j) solved
  rw [product_slice h order k (slots f e k) (order k)] at cut
  change panel2 M f e k * T.submatrix V id = _ at cut
  have inv : T.submatrix V id = (panel2 M f e k)⁻¹ * M.submatrix (slots f e k) y := by
    rw [← cut]
    exact (Matrix.nonsing_inv_mul_cancel_left _ _
      (isUnit_iff_ne_zero.mpr ((h.det_iff_panels order).mp hn k))).symm
  have lhs : (residual M f).submatrix x y = M.submatrix x y - M.submatrix x f * T := by
    rw [residual,Matrix.mul_assoc]
    ext i j
    rfl
  rw [lhs,product_slice h order k x hx,Matrix.mul_assoc,← inv]

open UMP.Root

/-- Cramer's row formula in exactly the orientation of the root scan. -/
theorem solve2_eliminate {R : Type*} (c b z : R → F) (E : Fin 2 → R)
    (P : Matrix (Fin 2) (Fin 2) F) (first : ∀ u, P u 0 = c (E u))
    (second : ∀ u, P u 1 = b (E u)) (hp : P.det ≠ 0)
    (l u : F) (sol : ∀ j, z (E j) = P j 0*l + P j 1*u) (i : R) :
    z i - (c i*l + b i*u) = eliminate2 c b (E 0) (E 1) z i := by
  rw [det_fin_two,first,first,second,second,mul_comm (b (E 0))] at hp
  have left := sol 0
  have right := sol 1
  rw [first,second] at left right
  unfold eliminate2 minor2
  rw [left,right]
  apply mul_right_cancel₀ hp
  simp only [sub_mul,mul_right_comm (_ / _) _ (_ - _),div_mul_cancel₀ _ hp]
  ring

theorem Complementary.eliminate2 {X : Type*} (h : Complementary d g M)
    (order : Graded g f e) (hn : (M.submatrix f f).det ≠ 0) (k : Fin (d+1))
    (x : X → U) (hx : ∀ i, g (x i) = k.val) (E : Fin 2 → X)
    (he : ∀ u, x (E u) = slots f e k u) (y : U) (i : X) :
    residual M f (x i) y =
      Root.eliminate2 (fun j => M (x j) (slots f e k.rev 0))
        (fun j => M (x j) (slots f e k.rev 1)) (E 0) (E 1) (fun j => M (x j) y) i := by
  let Y := fun _ : Unit => y
  let P := panel2 M f e k
  let T := P⁻¹ * M.submatrix (slots f e k) Y
  have hp : P.det ≠ 0 := (h.det_iff_panels order).mp hn k
  have sol : P * T = M.submatrix (slots f e k) Y :=
    Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hp)
  have eq := h.schur2 order hn k x Y hx
  rw [Matrix.mul_assoc] at eq
  change (residual M f).submatrix x Y i () = _
  rw [eq]
  change M (x i) y - (M.submatrix x (slots f e k.rev) * T) i () = _
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  refine solve2_eliminate (fun j => M (x j) (slots f e k.rev 0))
    (fun j => M (x j) (slots f e k.rev 1)) (fun j => M (x j) y) E P
    (fun j => by rw [he]; rfl) (fun j => by rw [he]; rfl) hp (T 0 ()) (T 1 ()) ?_ i
  · intro j
    rw [he]
    have h' := congrArg (fun L : Matrix (Fin 2) Unit F => L j ()) sol
    simpa only [Matrix.mul_apply,Fin.sum_univ_two,submatrix_apply,Y] using h'.symm

end UMP.Shell.Chain
