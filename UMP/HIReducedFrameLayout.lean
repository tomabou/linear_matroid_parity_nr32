import UMP.ShellBorderFamily
import UMP.HICutContractMask

/-! # Cofactor contraction on a single set of named slots

No global balance is assumed. In particular, the slot set can be the
disjoint sum of row and column indices of a rectangular table.
-/
namespace UMP.HI.PhaseLink.Reduced.Layout
open UMP.Shell.Contact UMP.Shell.Border Finset Sum Matrix

variable {T V J F : Type} [Fintype T] [DecidableEq T] [DecidableEq V]
    [Fintype J] [DecidableEq J] [Field F]
    (G : J → Gate V) (name : T → V) (side : T → Bool)

abbrev Large (i : J) := {x : T // name x ∈ (G i).H ∧ side x = (G i).b}
abbrev Small (i : J) := {x : T // name x ∈ (G i).H ∧ side x ≠ (G i).b}
abbrev Ext := {x : T // ∀ i, name x ∉ (G i).H}

def Balance := ∀ i, Fintype.card (Large G name side i) = Fintype.card (Small G name side i) + 1

variable {G name side}

noncomputable def expand (h : Balance G name side) (i : J) :
    Option (Small G name side i) ≃ Large G name side i :=
  Fintype.equivOfCardEq (by rw [Fintype.card_option,h i])

noncomputable def left (h : Balance G name side) :
    Rows (Small G name side) (Ext G name) → T :=
  Sum.elim (fun p => (expand h p.1 p.2).val) Subtype.val

def right : Sigma (Small G name side) → T := fun p => p.2.val

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
theorem split (h : Balance G name side)
    (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H) :
    Function.Bijective (Sum.elim (left h) (right (G := G) (name := name) (side := side))) := by
  have one (i j : J) {x y : T} (hx : name x ∈ (G i).H)
      (hy : name y ∈ (G j).H) (e : x = y) : i = j := by
    subst y
    exact of_not_not fun ne => disjoint_left.mp (sep i j ne) hx hy
  constructor
  · rintro ((⟨i,x⟩|e)|⟨i,x⟩) ((⟨j,y⟩|f)|⟨j,y⟩) eq <;>
      simp only [left,right,Sum.elim_inl,Sum.elim_inr] at eq
    · obtain rfl := one i j (expand h i x).property.1 (expand h j y).property.1 eq
      rw [(expand h i).injective (Subtype.ext eq)]
    · exact (f.property i (eq ▸ (expand h i x).property.1)).elim
    · obtain rfl := one i j (expand h i x).property.1 y.property.1 eq
      exact (y.property.2 (eq ▸ (expand h i x).property.2)).elim
    · exact (e.property j (eq.symm ▸ (expand h j y).property.1)).elim
    · rw [Subtype.ext eq]
    · exact (e.property j (eq.symm ▸ y.property.1)).elim
    · obtain rfl := one i j x.property.1 (expand h j y).property.1 eq
      exact (x.property.2 (eq.symm ▸ (expand h i y).property.2)).elim
    · exact (f.property i (eq ▸ x.property.1)).elim
    · obtain rfl := one i j x.property.1 y.property.1 eq
      rw [Subtype.ext eq]
  · intro z
    by_cases hz : ∀ i, name z ∉ (G i).H
    · exact ⟨inl (inr ⟨z,hz⟩),rfl⟩
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    by_cases b : side z = (G i).b
    · let k : Large G name side i := ⟨z,hi,b⟩
      exact ⟨inl (inl ⟨i,(expand h i).symm k⟩),congrArg Subtype.val ((expand h i).apply_symm_apply k)⟩
    · exact ⟨inr ⟨i,⟨z,hi,b⟩⟩,rfl⟩

variable (h : Balance G name side) (M : Matrix T T F)

noncomputable def inner (i : J) :
    Matrix (Option (Small G name side i)) (Small G name side i) F :=
  M.submatrix (Subtype.val ∘ expand h i) Subtype.val

noncomputable def condensed :=
  let W := frame (inner h M) (Ext G name)
  Wᵀ * M.submatrix (left h) (left h) * W

omit [Fintype J] [DecidableEq T] in
theorem arrange (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (flip : ∀ x y, M x y = -M y x)
    (inward : ∀ i (y : Small G name side i) x, M x y.val ≠ 0 →
      name x ∈ (G i).H ∧ side x = (G i).b) :
    let p := Sum.elim (left h) (right (G := G) (name := name) (side := side))
    let Y := blocks (inner h M) (Ext G name)
    M.submatrix p p = fromBlocks (M.submatrix (left h) (left h)) Y (-Yᵀ) 0 := by
  intro p Y
  have up (x : Rows (Small G name side) (Ext G name)) (y : Sigma (Small G name side)) :
      M (left h x) (right y) = Y x y := by
    rcases y with ⟨j,k⟩
    rcases x with ⟨i,z⟩|x
    · by_cases e : i = j
      · subst j
        simp only [Y,blocks,of_apply,Sum.elim_inl,blockDiagonal'_apply_eq]
        rfl
      · simp only [Y,blocks,of_apply,Sum.elim_inl,blockDiagonal'_apply_ne _ _ _ e]
        by_contra nz
        exact disjoint_left.mp (sep i j e)
          (expand h i z).property.1 (inward j k _ nz).1
    · change _ = 0
      by_contra nz
      exact x.property j (inward j k _ nz).1
  ext x y
  rcases x with x|⟨i,k⟩ <;> rcases y with y|⟨j,l⟩
  · rfl
  · exact up x ⟨j,l⟩
  · exact (flip _ _).trans (congrArg Neg.neg (up y ⟨i,k⟩))
  · change M k.val l.val = 0
    by_contra nz
    have a := inward j l _ nz
    by_cases eq : i = j
    · subst j
      exact k.property.2 a.2
    · exact disjoint_left.mp (sep i j eq) k.property.1 a.1

theorem compress (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (flip : ∀ x y, M x y = -M y x)
    (inward : ∀ i (y : Small G name side i) x, M x y.val ≠ 0 →
      name x ∈ (G i).H ∧ side x = (G i).b) :
    M.det ≠ 0 ↔ (condensed h M).det ≠ 0 := by
  let p := Equiv.ofBijective _ (split h sep)
  have r := det_submatrix_equiv_self p M
  change (M.submatrix (Sum.elim (left h) right) (Sum.elim (left h) right)).det = _ at r
  rw [arrange h M sep flip inward] at r
  have e := contract (inner h M) (M.submatrix (left h) (left h))
  rw [r] at e
  exact e

end UMP.HI.PhaseLink.Reduced.Layout
