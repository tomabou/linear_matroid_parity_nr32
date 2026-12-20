import UMP.HIShellIndexShape
import UMP.HIReducedTipReport
import UMP.HIReducedFixed

/-! # Reduce the unrestricted contract to the square frames of an arbitrary dictionary -/
namespace UMP.HI.Face.Stair
open Dictionary Augment Finset Matrix Shell.Chain
open scoped symmDiff

variable {I E F : Type} {n r a : ℕ} [Field F] [DecidableEq I] [Fintype I]
    [AddCommGroup E] [Module F E] {A : PairMatrix F r n} {s : Selection n}
    {Z : Finset (Fin r)} {B : Table I E F r} {g : Fin n → I} {x : I → Selection n → E}
    {b : Coord I E r → ℕ}

/-- The square test can use completion directly. Neither implication
requires a prior nonvanishing assumption on the other side. -/
theorem contracts_of_shape (h : Completed A s Z)
    (law : Law B) (localCount : LocalSides x g s b)
    (single : ∀ z : Fin r, b (.inr (.inr z)) = 1)
    (bi : Complementary 1 b B)
    (square : ∀ j W, W ⊆ Z → (Z \ W).card = 2*j →
      ∀ Q : Selection n, PhaseLink.Shape s (s ∆ Q) a j →
        (Completed A (s ∆ Q) W ↔ (boundary B x g (size g Q) (Z \ W) Q).det ≠ 0)) :
    Contracts B g x h a := by
  rintro j W sub num Q vol _ rfl
  constructor
  · intro ok
    exact (square j W sub num Q (pivot_shape h num vol ok)).mp ((pivot_iff h).mp ok).2
  · intro nz
    have sh := boundary_shape law localCount single bi num vol nz
    exact (pivot_iff h).mpr ⟨sub,(square j W sub num Q sh).mpr nz⟩

end UMP.HI.Face.Stair

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Frozen Config Cover Finset Reverse Augment Matrix Sum
open UMP.Shell.Contact UMP.Shell.Border
open scoped symmDiff
set_option synthInstance.maxSize 4096

namespace Display
variable {F I V J : Type} [Field F] [DecidableEq V] [Fintype V] [Fintype I]

def place (f : I → V) : Matrix V I F :=
  Matrix.of fun y x => if y = f x then 1 else 0

theorem scatter (f : I → V) (X : Matrix V V F) (R : Matrix I J F) :
    Rᵀ * X.submatrix f f * R = (place (F := F) f * R)ᵀ * X * (place (F := F) f * R) := by
  have h : X.submatrix f f = (place f)ᵀ * X * place f := by
    ext i j
    simp [place,mul_apply]
  rw [h,transpose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype V] in
theorem value (f : I → V) (R : Matrix I J F) (j : J) (y : V) :
    (place (F := F) f * R) y j = ∑ x, if y = f x then R x j else 0 := by
  simp [place,mul_apply,ite_mul]

end Display

variable {F : Type} [Field F] {n r N j a : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {I : Type} [Fintype I] [DecidableEq I]
    {L : Frozen.Selection (Node n r N) I} {S : Support (Node n r N)}

def pos (L : Frozen.Selection (Node n r N) I) := Sum.map L.row L.col

noncomputable def printed (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (ps : List (Pivot (Node n r N)))
    (v : UMP.Selection n) (L : Frozen.Selection (Node n r N) I) :=
  Display.place (pos L) * Cuts.report (outerGate s Z t j v) L.row L.col
    (cutOrder s Z t j v) (L.minor (tightTable s Z t j ps)) (visible s Z t j)

theorem printed_cut (i : ↥(maxima s Z t j)) :
    (printed s Z t j ps v L).col (inl i) =
      fun y => ∑ x, if y = pos L x then exposure s Z t j ps v (cutOrder s Z t j v) L i x
        else 0 := by
  funext y
  simp [printed,Matrix.col,Display.value,Cuts.report,exposure]

theorem printed_ext (e : Cuts.Ext (outerGate s Z t j v) L.row L.col) :
    (printed s Z t j ps v L).col (inr e) =
      (Pi.single (pos L e.val) 1 : _ → F) := by
  funext y
  simp [printed,Matrix.col,mul_apply,Display.place,Cuts.report,Pi.single_apply]

/-- The same ambient matrix works even when the test is singular.
A maximal cut contributes its scattered report, each outside node a unit column. -/
theorem Frame.printed_test (f : Frame h t j ps v W a L S) (c : Contacts h t j ps) :
    let P := printed s Z t j ps v L
    Completed A v W ↔ (Pᵀ * fixedForm s Z t j ps * P).det ≠ 0 := by
  intro P
  have eq : Cuts.alt (L.minor (tightTable s Z t j ps)) =
      (fixedForm s Z t j ps).submatrix (pos L) (pos L) := by
    ext i k
    cases i <;> cases k <;> rfl
  rw [f.report_test c (c.src.ordered v)]
  simp only [Cuts.test,eq,Display.scatter]
  rfl

open Face.Stair UMP.Shell.Chain

/-- A sufficient test on actual square frames. The auxiliary bijection
is constructed here only after deriving dimensions from Shape. -/
theorem Contacts.contracts_of_printed (c : Contacts h t j ps)
    {G E : Type} [DecidableEq G] [Fintype G] [AddCommGroup E] [Module F E]
    {B : Table G E F r} {g : Fin n → G} {x : G → UMP.Selection n → E}
    {b : Coord G E r → ℕ}
    (law : Law B) (count : LocalSides x g s b)
    (single : ∀ z : Fin r, b (inr (inr z)) = 1) (bi : Complementary 1 b B)
    (test : ∀ {a W} (Q : UMP.Selection n), W ⊆ Z → (Z \ W).card = 2*a →
      ∀ {I : Type} [Fintype I] [DecidableEq I] {L : Frozen.Selection (Node n r N) I}
        {S : Support (Node n r N)}, Frame h t j ps (s ∆ Q) W a L S →
      let P := printed s Z t j ps (s ∆ Q) L
      (Pᵀ * fixedForm s Z t j ps * P).det ≠ 0 ↔
        (Face.Stair.boundary B x g (size g Q) (Z \ W) Q).det ≠ 0) :
    Contracts B g x h j := by
  apply contracts_of_shape h law count single bi
  intro k W sub num Q sh
  have dim : 2 * (s ∆ Q).card + W.card = r := by
    rw [card_sdiff_of_subset sub] at num
    have := card_le_card sub
    have := h.2
    have := sh.count
    omega
  let e := Fintype.equivOfCardEq ((dimensions h sub).mpr dim)
  have f := c.src.materialize sh sub num e
  exact (f.printed_test c).trans (test Q sub num f)

end UMP.HI.PhaseLink.Reduced
