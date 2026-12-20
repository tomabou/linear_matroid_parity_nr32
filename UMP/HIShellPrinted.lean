import UMP.HIShellOutside
import UMP.HIShellGroupGrade
import UMP.HIReducedColumnTransfer

/-! # One column per maximal cut and one axis per physical exterior vertex -/
namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse Sum Matrix
open Face.Stair Face.Stair.Wires
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j a : ℕ} {s v Q : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {I : Type} [Fintype I] [DecidableEq I] {L : Frozen.Selection (Node n r N) I}
    {S : Support (Node n r N)}

open UMP.Shell.Border.Cuts

abbrev Positions (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (Q : UMP.Selection n) (D : Finset (Fin r)) :=
  ↥(maxima s Z t j) ⊕ Outside (counts s Z t j Q) ↥D

noncomputable def sheets (c : Contacts h t j ps) (Q : UMP.Selection n) (D : Finset (Fin r)) :
    Matrix (Node n r N ⊕ Node n r N) (Positions s Z t j Q D) F :=
  Matrix.of fun z => Sum.elim
    (fun i => localColumn s Z t j ps i.val (localSupport Q i.val) z)
    (fun e => (Pi.single (tagged s Z (outsideName c Q D e)) 1 : _ → F) z)

theorem printed_pos (f : Frame h t j ps v W a L S) (k : I ⊕ I) :
    pos L k = tagged s Z (Sum.elim L.row L.col k) := by
  rcases k with k|k
  · simp [pos,tagged,Named.tag,f.rows]
  · simp [pos,tagged,Named.tag,f.cols]

noncomputable def raw (c : Contacts h t j ps) (Q : UMP.Selection n) (D : Finset (Fin r)) :=
  (sheets c Q D)ᵀ * fixedForm s Z t j ps * sheets c Q D

theorem Frame.raw_iff (f : Frame h t j ps (s ∆ Q) W a L S) (c : Contacts h t j ps) :
    let P := printed s Z t j ps (s ∆ Q) L
    (Pᵀ * fixedForm s Z t j ps * P).det ≠ 0 ↔ (raw c Q (Z \ W)).det ≠ 0 := by
  obtain ⟨e,he⟩ := f.outside_index c (touch_toggle s Q)
  intro P
  apply Wires.transport _ P (sheets c Q (Z \ W)) ((Equiv.refl _).sumCongr e)
  rintro (i|k)
  · obtain ⟨u,hu⟩ := f.column_Q (c.src.ordered _) i
    refine ⟨u,?_⟩
    change (printed s Z t j ps (s ∆ Q) L).col (inl i) = _
    rw [printed_cut]
    exact hu
  · refine ⟨1,?_⟩
    change (printed s Z t j ps (s ∆ Q) L).col (inr (e k)) = _
    rw [printed_ext,printed_pos f,he,Units.val_one,one_smul]
    rfl

theorem tag_name (s : UMP.Selection n) (Z : Finset (Fin r)) (z : Node n r N) :
    Sum.elim id id (tagged s Z z) = z := by
  unfold tagged Named.tag
  split <;> rfl

theorem Source.tight_bipartite (src : Source h t j ps) :
    Bipartite (setup s Z N).base (tightTable s Z t j ps) := by
  intro x y nz
  apply src.bi
  unfold tightTable Chart.keepTight at nz
  split at nz
  · exact nz
  · contradiction

omit [Field F] in
theorem tag_slot (b : Bool) (z : Node n r N) :
    Sum.elim id id (Named.tag b z) = z := by
  unfold Named.tag
  split <;> rfl

theorem Source.tagged_contact (src : Source h t j ps) {x y : Node n r N}
    (adj : Adj (tightTable s Z t j ps) x y) :
    fixedForm s Z t j ps (tagged s Z x) (tagged s Z y) ≠ 0 := by
  rcases adj with ne|ne
  · obtain ⟨l,r⟩ := src.tight_bipartite _ _ ne
    simp only [tagged,Named.tag,l,r,↓reduceIte,Bool.false_eq_true]
    exact ne
  · obtain ⟨l,r⟩ := src.tight_bipartite _ _ ne
    simp only [tagged,Named.tag,l,r,↓reduceIte,Bool.false_eq_true]
    exact neg_ne_zero.mpr ne

theorem slot_contact {x y : Node n r N ⊕ Node n r N} (ne : fixedForm s Z t j ps x y ≠ 0) :
    Adj (tightTable s Z t j ps) (Sum.elim id id x) (Sum.elim id id y) := by
  rcases x with x|x <;> rcases y with y|y <;>
    simp [fixedForm,Face.Stair.Direct.skew] at ne
  · exact .inl ne
  · exact .inr ne

theorem raw_skew (c : Contacts h t j ps) (Q : UMP.Selection n) (D : Finset (Fin r))
    (i k : Positions s Z t j Q D) : raw c Q D i k = -raw c Q D k i := by
  have hx : (fixedForm s Z t j ps)ᵀ = -fixedForm s Z t j ps := by
    ext u v
    exact UMP.Shell.Border.Cuts.flip _ v u
  have eq : (raw c Q D)ᵀ = -raw c Q D := by
    unfold raw
    rw [transpose_mul,transpose_mul,transpose_transpose,hx,Matrix.neg_mul,Matrix.mul_neg,
      Matrix.mul_assoc]
  exact congrArg (fun B => B k i) eq

end UMP.HI.PhaseLink.Reduced
