import UMP.HIWallTest
import UMP.HIScaledForest

/-!
# Static records tested one linear functional at a time

A single decoded support must work for every test of one output.
In the opposite direction, each test may choose a different record.
The field elements in the records need not be normalized.
-/
namespace UMP.HI.PhaseLink.Reduced
open Face.Stair Face.Stair.Layout

structure WallPanel (W F : Type) (n : ℕ) where
  ids : List (UMP.Selection n)
  read : UMP.Selection n → W → F

namespace WallPanel
variable {W X F : Type} [Field F] {n k : ℕ} {U : UMP.Selection n}
    {test : UMP.Selection n → ((W → F) →ₗ[F] F) → Prop}
    {a : WallPanel W F n} {x : UMP.Selection n → W → F}

structure Valid (a : WallPanel W F n) (U : UMP.Selection n) (k : ℕ)
    (test : UMP.Selection n → ((W → F) →ₗ[F] F) → Prop) : Prop where
  actual : ∀ R ∈ a.ids, R ⊆ U ∧ R.card = k
  independent : LinearIndependent F (fun i : Fin a.ids.length => a.read (a.ids.get i))
  narrow : ∀ R ∈ a.ids, ∃ i l, ∀ z, a.read R z ≠ 0 → z = i ∨ z = l
  recover : ∀ R ∈ a.ids, ∀ β : (W → F) →ₗ[F] F, β (a.read R) ≠ 0 ↔ test R β
  detect : ∀ R, R ⊆ U → R.card = k → ∀ β, test R β → ∃ Q ∈ a.ids, β (a.read Q) ≠ 0

theorem Valid.ray (v : a.Valid U k test) (link : ∀ R β, test R β ↔ β (x R) ≠ 0)
    {R} (mem : R ∈ a.ids) : ∃ u : Fˣ, a.read R = (u : F) • x R :=
  Shell.ray_of_all_tests _ _ (fun β => not_iff_not.mp ((v.recover R mem β).trans (link R β)))

theorem Valid.basis (v : a.Valid U k test) (link : ∀ R β, test R β ↔ β (x R) ≠ 0) :
    StageBasis x U k (fun _ => True) a.ids := by
  classical
  let y := fun R => if R ∈ a.ids then a.read R else x R
  have scale : Rescaled F x y := by
    intro R
    by_cases mem : R ∈ a.ids
    · simpa [y,mem] using v.ray link mem
    · exact ⟨1,by simp [y,mem]⟩
  refine ⟨v.actual,scale.symm.independent ?_,?_,?_⟩
  · simpa only [y,List.get_mem,↓reduceIte] using v.independent
  · intro R mem
    obtain ⟨i,l,s⟩ := v.narrow R mem
    refine ⟨i,l,fun z nz => s _ ?_⟩
    simpa only [y,ite_eq_left mem] using (scale.coord R z).mpr nz
  · intro R sub len _
    apply Shell.span_iff_detect.mpr
    intro β nz
    obtain ⟨Q,mem,pass⟩ := v.detect R sub len β ((link R β).mpr nz)
    exact ⟨x Q,⟨Q,mem,(v.actual Q mem).1,(v.actual Q mem).2,rfl⟩,
      (link Q β).mp ((v.recover Q mem β).mp pass)⟩

theorem valid_of_basis (h : StageBasis x U k (fun _ => True) a.ids)
    (link : ∀ R β, test R β ↔ β (x R) ≠ 0)
    (rep : ∀ R ∈ a.ids, ∃ u : Fˣ, a.read R = (u : F) • x R) :
    a.Valid U k test := by
  classical
  let y := fun R => if R ∈ a.ids then a.read R else x R
  have scale : Rescaled F x y := by
    intro R
    by_cases mem : R ∈ a.ids
    · simpa [y,mem] using rep R mem
    · exact ⟨1,by simp [y,mem]⟩
  have zero (R) (mem : R ∈ a.ids) (β : (W → F) →ₗ[F] F) :
      β (a.read R) ≠ 0 ↔ β (x R) ≠ 0 := by
    obtain ⟨u,eq⟩ := rep R mem
    rw [eq,map_smul,smul_eq_mul]
    simp [u.ne_zero]
  refine ⟨h.genuine,?_,?_,fun R mem β => (zero R mem β).trans (link R β).symm,?_⟩
  · simpa only [y,List.get_mem,↓reduceIte] using scale.independent h.independent
  · intro R mem
    simpa only [y,ite_eq_left mem] using (h.rescale scale).sparse R mem
  · intro R sub len β pass
    obtain ⟨_,⟨Q,mem,_,_,rfl⟩,nz⟩ := Shell.span_iff_detect.mp
      (h.span R sub len trivial) β ((link R β).mp pass)
    exact ⟨Q,mem,(zero Q mem β).mpr nz⟩

def forest [DecidableEq W] (f : Forest W X F n) : WallPanel W F n := ⟨f.records,f.representative⟩

theorem forest_valid [DecidableEq W] {f : Forest W X F n} (h : f.Sound x U k)
    (link : ∀ R β, test R β ↔ β (x R) ≠ 0) :
    (forest f).Valid U k test := by
  apply valid_of_basis h.stageBasis link
  intro R m
  obtain ⟨_,_,_,_,_,eq,u,e⟩ := h.witness m
  exact ⟨u,eq.trans e⟩

end WallPanel
end UMP.HI.PhaseLink.Reduced
