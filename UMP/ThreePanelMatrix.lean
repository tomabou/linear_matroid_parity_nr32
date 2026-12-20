import UMP.ThreePanelChart
import UMP.HICutContractIndex

/-!
# The cumulative minor of the two rectangles

The test uses one original pair of coordinates for every changed label
and one original coordinate per consumed singleton. A pairwise shear is
applied once, when the dictionary is opened. The argument compares
determinants, including cancellation.
-/
namespace UMP.Dictionary.Three.Batch
open Augment Matrix Sum Finset HI.Reverse HI.Face.Stair.Direct
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ} {s t : Selection n}
    {Z W : Finset (Fin r)} {A : PairMatrix F r n}


noncomputable section
variable (h : Completed A s Z)

theorem key_eq (i j : Both s t Z W) :
    chartMatrix h (key i) (key j) = skew (rect h t W) i j := by
  have fresh (p : Fresh s t) (u : Origin n r) : raw h (inl (name p)) u = 0 :=
    row_fresh h _ _ (mem_sdiff.mp p.1.property).2 _
  cases i <;> cases j <;> simp [key,chartMatrix,skew,col_old,fresh,rect]

theorem rect_det (e : ↥(removed s t Z W) ≃ Fresh s t) :
    ((rect h t W).submatrix id e).det = ((view e Three.side).minor (tight h)).det := by
  let p := (Equiv.sumEmpty (↥(removed s t Z W)) (Fin 0)).symm
  rw [← det_submatrix_equiv_self p ((view e Three.side).minor (tight h))]
  congr 1
  ext i j
  have eq : embed n r 0 (source i.val) = old i.val := by
    cases i.val <;> rfl
  exact congrArg (fun v => tight h v (inl (name (e j)))) eq

theorem key_exchange (b : Blocked A s) {k : ℕ} (hw : W ⊆ Z)
    (size : (Z \ W).card = 2*k) (len : distance s t = 3*k) :
    ((chartMatrix h).submatrix (key (s := s) (t := t) (Z := Z) (W := W)) key).det ≠ 0 ↔
      Completed A t W := by
  have eq : (chartMatrix h).submatrix (key (s := s) (t := t) (Z := Z) (W := W)) key =
      skew (rect h t W) := by
    ext i j
    exact key_eq h i j
  rw [eq,skew_iff]
  constructor
  · rintro ⟨e,hdet⟩
    rw [rect_det] at hdet
    exact (tight_exchange h e b hw size len).mp hdet
  · intro ok
    let e := Fintype.equivOfCardEq ((dimensions (t := t) h hw).mpr ok.2)
    exact ⟨e,by rw [rect_det]; exact (tight_exchange h e b hw size len).mpr ok⟩

end

end UMP.Dictionary.Three.Batch
