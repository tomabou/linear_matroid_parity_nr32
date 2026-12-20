import UMP.HIWallTestFull

/-! # Probing the true child family and replacing by its stage lists -/

namespace UMP.HI.PhaseLink.Reduced.Named

open UMP.Shell.Contact UMP.Shell.Border Finset Matrix Face.Stair

variable {V F I : Type} [DecidableEq V] [Field F] [Fintype V] [Fintype I] [DecidableEq I]
    {U : Finset V} {base : V → Bool} {g : Gate V} {l : List (Gate V)}
    {A : V → V → F} {showAt : V → Bool} {β : (V ⊕ V → F) →ₗ[F] F}
    {G : I → Gate V}

theorem test_full
    (sub : ∀ q ∈ l, q.H ⊆ g.H) (mem : ∀ i, G i ∈ l)
    (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (cover : ∀ q ∈ l, ∃ i, q.H ⊆ (G i).H) :
    Test U base g l A showAt β ↔ (∀ q ∈ l, balance U base q) ∧
      ∃ h : balance U base g,
        (full_test h A showAt β G (trueChild U base G l A)).det ≠ 0 := by
  have eq := test_contract U base g l A showAt β G sub mem sep cover
  constructor
  · intro ok
    obtain ⟨h,nz⟩ := eq.mp ok
    exact ⟨ok.1,h,(contracted_iff h A showAt β G l sub mem ok.1).mp nz⟩
  · rintro ⟨bal,h,nz⟩
    exact eq.mpr ⟨h,(contracted_iff h A showAt β G l sub mem bal).mpr nz⟩

variable {n : ℕ} {x : I → UMP.Selection n → V ⊕ V → F}
    {S P : I → UMP.Selection n} {records : I → List (UMP.Selection n)}

/-- The block of direct slots is frozen, including the test position.
Children may use physical names which did not occur in the original support. -/
theorem replace_panel (h : balance U base g)
    (inside : ∀ i, P i ⊆ S i)
    (bases : ∀ i, Layout.StageBasis (x i) (S i) (P i).card (fun _ => True) (records i))
    (old : (full_test h A showAt β G (fun i => x i (P i))).det ≠ 0) :
    ∃ Q : I → UMP.Selection n,
      (∀ i, Q i ∈ records i ∧ Q i ⊆ S i ∧ (Q i).card = (P i).card) ∧
      (full_test h A showAt β G (fun i => x i (Q i))).det ≠ 0 := by
  let T := panel h G (fun i => x i (P i))
  obtain ⟨Q,B,good,labels,other,nz⟩ :=
    Wall.stage_replace (T := T) (full_alt A showAt β g.b) old inside bases
      (fun _ => pad V F) (fun _ => ⟨1,(one_smul _ _).symm⟩)
  have e : B = panel h G (fun i => x i (Q i)) := by
    ext y j
    cases j with
    | inl i => exact congrFun (labels i) y
    | inr i => exact congrFun (other i) y
  rw [e] at nz
  exact ⟨Q,good,nz⟩

/-- Complete detection through a family of same-length child stages.
A decoded support only needs to work for this particular test. -/
theorem span_from_panels (Z : Set (V ⊕ V → F))
    (sub : ∀ q ∈ l, q.H ⊆ g.H) (mem : ∀ i, G i ∈ l)
    (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (cover : ∀ q ∈ l, ∃ i, q.H ⊆ (G i).H)
    (inside : ∀ i, P i ⊆ S i)
    (bases : ∀ i, Layout.StageBasis (x i) (S i) (P i).card (fun _ => True) (records i))
    (real : ∀ i, trueChild U base G l A i = x i (P i))
    (detect : ∀ β : (V ⊕ V → F) →ₗ[F] F, ∀ h : balance U base g,
      ∀ Q : I → UMP.Selection n,
      (∀ i, Q i ∈ records i ∧ Q i ⊆ S i ∧ (Q i).card = (P i).card) →
      (full_test h A showAt β G (fun i => x i (Q i))).det ≠ 0 →
        ∃ z ∈ Z, β z ≠ 0) :
    read U base g l A showAt ∈ Submodule.span F Z := by
  apply Shell.span_iff_detect.mpr
  intro f nz
  have ok := (test_iff U base g l A showAt f).mpr nz
  obtain ⟨_,h,success⟩ := (test_full sub mem sep cover).mp ok
  rw [funext real] at success
  obtain ⟨Q,valid,hit⟩ := replace_panel h inside bases success
  exact detect f h Q valid hit

end UMP.HI.PhaseLink.Reduced.Named
