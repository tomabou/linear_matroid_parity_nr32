import UMP.FrozenTrace

/-!
# Whole-block Schur complement of a trace

Reindexing the mandatory pairs by any finite enumeration gives a single
invertible block. Scalar elimination and a single matrix inverse give the
same old entries. The proof compares determinants of the empty old minor
and one-by-one old minors.
-/

namespace UMP.Frozen.Pivot

variable {V F : Type*} {n a : ℕ}

def join (n a : ℕ) : Fin n ⊕ Fin a ≃ Fin (n+a) :=
  (Equiv.sumComm (Fin n) (Fin a)).trans (finSumFinEquiv.trans (finCongr (Nat.add_comm a n)))

theorem pad_left (s : Pivot V → V) (u : Fin n → V) (ps : List (Pivot V)) (i : Fin n) :
    pad s u ps (join n ps.length (.inl i)) = u i := by
  induction ps with
  | nil =>
    have hi : join n ([] : List (Pivot V)).length (.inl i) = i := by
      ext
      simp [join]
    rw [hi,pad]
  | cons p ps ih =>
    have hi : join n (p :: ps).length (.inl i) = (join n ps.length (.inl i)).succ := by
      ext
      simp [join]
      omega
    rw [hi,pad,Fin.cons_succ,ih]

theorem pad_right (s : Pivot V → V) (u : Fin n → V) (ps : List (Pivot V))
    (i : Fin ps.length) :
    pad s u ps (join n ps.length (.inr i)) = s (ps.get i) := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons p ps ih =>
    cases i using Fin.cases with
    | zero =>
      have hz : join n (p :: ps).length (.inr 0) = 0 := by ext; simp [join]
      rw [hz,pad,Fin.cons_zero,List.get_cons_zero]
    | succ j =>
      have hj : join n (p :: ps).length (.inr j.succ) = (join n ps.length (.inr j)).succ := by
        ext
        simp [join]
      rw [hj,pad,Fin.cons_succ,ih]
      rfl

variable [Field F] {A : V → V → F} {ps : List (Pivot V)} (e : Fin a ≃ Fin ps.length)

def mandatory (A : V → V → F) (ps : List (Pivot V)) (e : Fin a ≃ Fin ps.length) :
    Matrix (Fin a) (Fin a) F :=
  Matrix.of fun i j => A (ps.get (e i)).row (ps.get (e j)).col

theorem Reverse.fromBlocks (h : Reverse A ps) (u v : Fin n → V) :
    (Matrix.fromBlocks (Matrix.of fun i j => A (u i) (v j))
      (Matrix.of fun i j => A (u i) (ps.get (e j)).col)
      (Matrix.of fun i j => A (ps.get (e i)).row (v j))
      (mandatory A ps e)).det =
        factors A ps * (Matrix.of fun i j => run A ps (u i) (v j)).det := by
  let g := ((Equiv.refl (Fin n)).sumCongr e).trans (join n ps.length)
  rw [← h.det_block u v,← Matrix.det_submatrix_equiv_self g]
  congr 1
  ext i j
  cases i <;> cases j <;> simp [block,mandatory,g,pad_left,pad_right]

theorem Reverse.mandatory_det (h : Reverse A ps) :
    (mandatory A ps e).det = factors A ps := by
  have he := h.fromBlocks e (n := 0) Fin.elim0 Fin.elim0
  have hz : (Matrix.of fun (i : Fin 0) j => A (Fin.elim0 i) (ps.get (e j)).col) = 0 := by
    ext i
    exact Fin.elim0 i
  simp only [hz,Matrix.det_fromBlocks_zero₁₂,Matrix.det_isEmpty,one_mul,mul_one] at he
  exact he

theorem Reverse.schur (h : Reverse A ps) (x y : V) :
    A x y - (∑ j, (∑ i, A x (ps.get (e i)).col * (mandatory A ps e)⁻¹ i j) *
      A (ps.get (e j)).row y) = run A ps x y := by
  have hn := (h.mandatory_det e).trans_ne h.nonzero
  let inv : Invertible (mandatory A ps e) := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hn)
  have he := h.fromBlocks e (n := 1) (fun _ => x) (fun _ => y)
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,h.mandatory_det,
    Matrix.det_fin_one,Matrix.det_fin_one] at he
  have a := mul_left_cancel₀ h.nonzero he
  simpa only [Matrix.sub_apply,Matrix.mul_apply,Matrix.of_apply] using a

end UMP.Frozen.Pivot
