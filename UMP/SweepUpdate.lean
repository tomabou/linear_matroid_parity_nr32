import UMP.Initial

/-!
# Numerical sweep of the singleton rows

On accepting a pair, two rows disappear. On every surviving row the new
linear functional is the old one minus the unique linear combination of
the pivot rows cancelling both new columns. Only entries of the active
table are needed, even if the order in which pairs are offered changes.
-/

namespace UMP.UnitPhase
open Augment Dictionary Finset Module

variable {F : Type} [Field F] {r n : ℕ} {A M : PairMatrix F r n}
    {s : Selection n} {Z : Finset (Fin r)} {i : Fin n}

def Valid (h : Completed A s Z) (M : PairMatrix F r n) : Prop :=
  ∀ (x : ↥Z) (j : Fin n) (b : Bool), M x.val (j,b) = residual h j b x

theorem start_valid (A : PairMatrix F r n) : Valid (initial A) A :=
  fun x j b => (initial_residual A j b x).symm

def delta (M : PairMatrix F r n) (i : Fin n) (x y : Fin r) : F :=
  M x (i,false) * M y (i,true) - M y (i,false) * M x (i,true)

def update (M : PairMatrix F r n) (i : Fin n) (x y : Fin r) : PairMatrix F r n :=
  Matrix.of fun z j =>
    M z j - (delta M i z y / delta M i x y) * M x j -
      (delta M i x z / delta M i x y) * M y j

private theorem killed (x y z : Fin r) (h : delta M i x y ≠ 0) (b : Bool) :
    update M i x y z (i,b) = 0 := by
  simp only [update, Matrix.of_apply]
  field_simp
  cases b <;> unfold delta <;> ring

private noncomputable def row (h : Completed A s Z) (x : ↥Z) :=
  h.basis.coord (.inr x)

private theorem row_real (h : Completed A s Z) (x : ↥Z)
    (j : Fin n) (hj : j ∈ s) (b : Bool) :
    row h x (fun k => A k (j,b)) = 0 := by
  change h.basis.coord (.inr x) (augmentedColumns A s Z (.inl (⟨j,hj⟩,b))) = 0
  rw [← h.basis_apply, Basis.coord_apply, Basis.repr_self_apply, ite_eq_right (by simp)]

private theorem row_single (h : Completed A s Z) (x : ↥Z)
    (w : Fin r) (hw : w ∈ Z) :
    row h x (Pi.single w 1) = if w = x.val then 1 else 0 := by
  change h.basis.coord (.inr x) (augmentedColumns A s Z (.inr ⟨w,hw⟩)) = _
  rw [← h.basis_apply, Basis.coord_apply, Basis.repr_self_apply]
  simp [Subtype.ext_iff]

theorem update_valid {h : Completed A s Z} (v : Valid h M) {x y : ↥Z}
    (hn : delta M i x.val y.val ≠ 0) (g : Completed A (insert i s) (drop Z x y)) :
    Valid g (update M i x.val y.val) := by
  intro z j b
  have incl : drop Z x y ⊆ Z := (erase_subset _ _).trans (erase_subset _ _)
  let z' : ↥Z := ⟨z.val, incl z.property⟩
  let a := delta M i z.val y.val / delta M i x.val y.val
  let c := delta M i x.val z.val / delta M i x.val y.val
  let L := row h z' - a • row h x - c • row h y
  have value (k : Fin n) (d : Bool) :
      L (fun t => A t (k,d)) = update M i x.val y.val z.val (k,d) := by
    change residual h k d z' - a * residual h k d x - c * residual h k d y = _
    rw [← v, ← v, ← v]
    rfl
  have hl : L = row g z := by
    apply g.basis.ext
    intro t
    rw [g.basis_apply]
    rcases t with ⟨⟨k,hk⟩,d⟩|⟨w,hw⟩
    · change L (fun t => A t (k,d)) = row g z (fun t => A t (k,d))
      rw [row_real g z k hk]
      rcases mem_insert.mp hk with rfl | hm
      · rw [value, killed _ _ _ hn]
      · simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, row_real h _ k hm,
          smul_zero, sub_zero]
    · change L (Pi.single w 1) = row g z (Pi.single w 1)
      have hy := (mem_erase.mp hw).1
      have hx := (mem_erase.mp (mem_erase.mp hw).2).1
      simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, row_single g z w hw,
        row_single h _ w (incl hw), ite_eq_right hy, ite_eq_right hx, smul_zero, sub_zero]
      rfl
  rw [← value, hl]
  rfl

end UMP.UnitPhase
