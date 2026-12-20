import UMP.HIReducedColumn
import UMP.ShellBorderGates

/-! # Arbitrary linear tests at an actual wall

The added column is a formal test. No global proposal, singleton set, or
nonsingular completion is supplied. An imbalanced wall or descendant
fails every test, in agreement with the definition of the local column.
-/

namespace UMP.Shell.Border
open Matrix

variable {E C F : Type} [DecidableEq E] [Fintype C] [DecidableEq C] [Field F]

/-- Test in physical coordinates before identifying repeated names. -/
noncomputable def probe (A : Matrix (Option C) C F) (p : Option C → Bool)
    (name : Option C → E) (β : (E → F) →ₗ[F] F) : Matrix (Option C) (Option C) F :=
  complete A (project p (fun i => β (Pi.single (name i) 1)))

theorem probe_det (A : Matrix (Option C) C F) (p : Option C → Bool)
    (name : Option C → E) (β : (E → F) →ₗ[F] F) :
    (probe A p name β).det = β (scatter A p name) := by
  have e : scatter A p name =
      ∑ i, visible A p i • (Pi.single (name i) 1 : E → F) := by
    funext x
    simp [scatter,Finset.sum_apply,Pi.single_apply]
  rw [probe,← visible_test,e,map_sum]
  simp only [dotProduct,map_smul,smul_eq_mul]

end UMP.Shell.Border

namespace UMP.HI.PhaseLink.Reduced

open UMP.Shell.Contact UMP.Shell.Border

namespace Named
variable {V F : Type} [DecidableEq V] [Field F]
    (U : Finset V) (base : V → Bool) (g : Gate V) (l : List (Gate V))
    (A : V → V → F) (showAt : V → Bool) (β : (V ⊕ V → F) →ₗ[F] F)

noncomputable def matrix (h : balance U base g) :=
  Shell.Border.probe (rect U base g l A h) (keep U base g l showAt h) (tag g.b ∘ large U base g h) β

def Test : Prop :=
  (∀ q ∈ l, balance U base q) ∧ ∃ h, (matrix U base g l A showAt β h).det ≠ 0

theorem test_iff :
    Test U base g l A showAt β ↔ β (read U base g l A showAt) ≠ 0 := by
  classical
  by_cases sub : ∀ q ∈ l, balance U base q
  · by_cases h : balance U base g
    · simp only [Test,and_iff_right sub,read,ite_eq_left sub,dite_eq_left h,matrix,probe_det]
      exact ⟨fun ⟨_,nz⟩ => nz,fun nz => ⟨h,nz⟩⟩
    · simp [Test,read,h]
  · simp [Test,read,sub]

end Named

open Dictionary Config Cover Augment Peel Reverse
open scoped symmDiff

variable {F : Type} [Field F] {n r N : ℕ} (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (ps : List (Frozen.Pivot (Node n r N)))
    (H : Finset (Node n r N)) (P : UMP.Selection n)

def Named.LocalTest (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) : Prop :=
  let u := s ∆ P
  let g := gate s Z t j u H
  Named.Test (region s Z t j u) (setup s Z N).base g (Cuts.below g (cutOrder s Z t j u))
    (tightTable s Z t j ps) (visible s Z t j) β

theorem Named.localTest_iff (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
    Named.LocalTest s Z t j ps H P β ↔ β (localColumn s Z t j ps H P) ≠ 0 :=
  Named.test_iff _ _ _ _ _ _ _

end UMP.HI.PhaseLink.Reduced

namespace UMP.Shell

variable {E F : Type} [Field F] [AddCommGroup E] [Module F E]

/-- Success can be witnessed by a different generator for each test.
No common representative for the target is needed. -/
theorem span_iff_detect {x : E} {S : Set E} :
    x ∈ Submodule.span F S ↔
      ∀ β : E →ₗ[F] F, β x ≠ 0 → ∃ y ∈ S, β y ≠ 0 := by
  constructor
  · intro mem β nz
    by_contra! gone
    exact nz (LinearMap.mem_ker.mp
      ((Submodule.span_le.mpr (show S ⊆ LinearMap.ker β from
        fun y hy => LinearMap.mem_ker.mpr (gone y hy))) mem))
  · intro detects
    let M := Submodule.span F S
    by_contra out
    have nz : M.mkQ x ≠ 0 := mt (Submodule.Quotient.mk_eq_zero M).mp out
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero F nz
    obtain ⟨y,mem,ne⟩ := detects (f.comp M.mkQ) hf
    apply ne
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero M).mpr (Submodule.subset_span mem),map_zero]

/-- One test determines the support. That *same* decoded support must
subsequently pass exactly the same tests as the proposed direction. -/
theorem recover_from_probe {P : Type} {x : P → E} {z : E} {ok : P → Prop}
    (test : P → (E →ₗ[F] F) → Prop)
    (read : ∀ R β, test R β ↔ β (x R) ≠ 0)
    (decode : ∀ β₀ : E →ₗ[F] F, β₀ z ≠ 0 →
      ∃ R, ok R ∧ ∀ β : E →ₗ[F] F, test R β ↔ β z ≠ 0)
    (nz : z ≠ 0) :
    ∃ R, ok R ∧ ∃ c : Fˣ, x R = c • z := by
  obtain ⟨β,hβ⟩ := Module.Projective.exists_dual_ne_zero F nz
  obtain ⟨R,valid,same⟩ := decode β hβ
  refine ⟨R,valid,ray_of_all_tests _ _ ?_⟩
  intro f
  exact not_iff_not.mp ((read R f).symm.trans (same f))

end UMP.Shell
