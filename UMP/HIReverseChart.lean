import UMP.HIReverseCore

/-!
# From pivot products to a named dictionary

Number surviving pairs by their list position, newest first. Endpoint
false is the tip and true the bud, even when the tip is a column.
The empty and one-entry old minors yield respectively the invertibility
of the mandatory block and its full Schur complement.
-/

namespace UMP.HI.Reverse
open Frozen Dictionary Augment

variable {V F : Type} {r n N : ℕ} {ps : List (Pivot V)}

abbrev Origin (n r : ℕ) := (Fin n × Bool) ⊕ Fin r

def side (ps : List (Pivot V)) (i : Fin ps.length) := !(ps.get i).tipRow

def names (E : Origin n r → V) (ps : List (Pivot V)) : Vertex n r ps.length → V
  | .inl p => E (.inl p)
  | .inr (.inl z) => E (.inr z)
  | .inr (.inr (i,b)) => if b = side ps i then (ps.get i).row else (ps.get i).col

theorem named (E : Origin n r → V) (ps : List (Pivot V)) :
    Named (names E ps) (side ps) ps (Equiv.refl _) := by
  constructor
  · intro i
    simp [names,extra]
  · intro i
    cases h : side ps i <;> simp [names,extra,h]

variable {s t : UMP.Selection n} {Z W : Finset (Fin r)}

def source : Index s Z → Origin n r
  | .inl p => .inl (p.1.val,p.2)
  | .inr i => .inr i.val

theorem names_old (E : Origin n r → V) (ps : List (Pivot V)) (i : Index s Z) :
    names E ps (old i) = E (source i) := by cases i <;> rfl

variable [Field F] {A : PairMatrix F r n} {M B : V → V → F}
    {E : Origin n r → V} {h : Completed A s Z}

def Starts (h : Completed A s Z) (E : Origin n r → V) (M : V → V → F) : Prop :=
  ∀ (i : Index s Z) (p : Fin n × Bool), p.1 ∉ s → M (E (source i)) (E (.inl p)) =
    fundamental h i p

def chart (E : Origin n r → V) (ps : List (Pivot V)) (B : V → V → F) :=
  restrict (names E ps) B

variable [DecidableEq V]

theorem Chain.schur {O : Set V} (tr : Chain O M B ps) :
    let D := Pivot.mandatory B ps (Equiv.refl _)
    D.det ≠ 0 ∧ ∀ x ∈ O, ∀ y ∈ O,
      B x y - (∑ j, (∑ i, B x (ps.get i).col * D⁻¹ i j) * B (ps.get j).row y) = M x y := by
  intro D
  obtain ⟨α,hn,hr⟩ := tr.ratio
  have blocks {m : ℕ} (u v : Fin m → V) (hu : ∀ i, u i ∈ O) (hv : ∀ j, v j ∈ O) :
      (Matrix.fromBlocks (Matrix.of fun i j => B (u i) (v j))
        (Matrix.of fun i j => B (u i) (ps.get j).col)
        (Matrix.of fun i j => B (ps.get i).row (v j)) D).det =
        α * (Matrix.of fun i j => M (u i) (v j)).det := by
    rw [← hr u v hu hv,← Matrix.det_submatrix_equiv_self (Pivot.join m ps.length)]
    congr 1
    ext i j
    cases i <;> cases j <;> simp [Pivot.block,D,Pivot.mandatory,Pivot.pad_left,Pivot.pad_right]
  have hD : D.det = α := by
    have e := blocks (m := 0) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun j => Fin.elim0 j)
    have hz : (Matrix.of fun (i : Fin 0) j => B (Fin.elim0 i) (ps.get j).col) = 0 := by
      ext i
      exact Fin.elim0 i
    simp only [hz,Matrix.det_fromBlocks_zero₁₂,Matrix.det_isEmpty,one_mul,mul_one] at e
    exact e
  refine ⟨hD.trans_ne hn,?_⟩
  intro x hx y hy
  let inv : Invertible D := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr (hD.trans_ne hn))
  have he := blocks (m := 1) (fun _ => x) (fun _ => y) (fun _ => hx) (fun _ => hy)
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,hD,Matrix.det_fin_one,
    Matrix.det_fin_one] at he
  simpa only [Matrix.sub_apply,Matrix.mul_apply,Matrix.of_apply] using mul_left_cancel₀ hn he

theorem Chain.realizes (tr : Chain (Set.range E) M B ps) (init : Starts h E M) :
    Realizes h (side ps) (chart E ps B) := by
  obtain ⟨unit,eq⟩ := tr.schur
  have name := named E ps
  unfold chart
  constructor
  · rw [name.core_eq]
    exact isUnit_iff_ne_zero.mpr unit
  · intro i p hp
    rw [← init i p hp,correction,name.core_eq]
    simp only [restrict,names_old,name.row,name.col,Equiv.refl_apply]
    exact eq _ ⟨_,rfl⟩ _ ⟨_,rfl⟩

def kept (ps : List (Pivot V)) (del : Pivot V → Bool) :=
  ps.filter (fun p => !del p)

def normalized (E : Origin n r → V) (B : V → V → F)
    (ps : List (Pivot V)) (del : Pivot V → Bool) :=
  chart E (kept ps del) (Pivot.run B (ps.filter del))

theorem realizes_normalized
    (tr : Pivot.Built (Set.range E) (Set.range E) M B ps)
    (init : Starts h E M) (del : Pivot V → Bool) :
    Realizes h (side (kept ps del)) (normalized E B ps del) := by
  apply from_trace tr del (Equiv.refl _) (named _ _)
  · intro i
    exact ⟨_,(names_old _ _ i).symm⟩
  · intro p _
    exact ⟨.inl p,rfl⟩
  · intro i p hp
    rw [names_old]
    exact init i p hp

end UMP.HI.Reverse
