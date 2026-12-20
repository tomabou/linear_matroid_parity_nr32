import UMP.HIShellSurfaceRun
import UMP.HIPhaseLinkFrame
import UMP.ShellChainWidthTerm
import UMP.ShellChainMinorGrade

/-!
# Dimension mismatch on the compressed boundary

A local cofactor that is nonzero must have at least one contributing
term. We count the two sides of that term in each active shell. Even if
the uncompressed proposal is not square, a nonzero boundary determinant
forces the missing dimension equation. No success or independence of the
proposal is assumed.
-/
namespace UMP.HI.Face.Stair
open Finset Matrix Shell.Chain Sum Dictionary Augment Layers Cover
open scoped symmDiff
variable {I E F : Type} {r n : ℕ} [Field F] [DecidableEq I] [Fintype I]

/-- Direct counting, with no assumption on the entries or their signs. -/
theorem ends_sum (h : I → ℕ) (D : Finset (Fin r))
    (f : Shell.Chain.V (Slots h) (↥D) → ℕ) :
    (∑ u : Ends h D, f u.val) =
      (∑ i, if hi : 0 < h i then
        f (inl ⟨i,⟨0,hi⟩⟩) + f (top D i hi).val else 0) +
        ∑ v : ↥D, f (inr (inr v)) := by
  let good := fun u : Shell.Chain.V (Slots h) (↥D) => keep owner level u = true
  rw [← Finset.sum_subtype (univ.filter good) (by simp [good]), Finset.sum_filter,
    Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sigma,
    ← add_assoc,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    by_cases hi : 0 < h i
    · rw [dite_eq_left hi]
      congr 1
      · rw [sum_eq_single_of_mem (⟨0,hi⟩ : Fin (h i)) (mem_univ _) ?_]
        · simp [keep, level]
        · intro a _ ne
          have : a.val ≠ 0 := fun eq => ne (Fin.ext eq)
          simp [keep, level,this]
      · let l : Fin (h i) := ⟨h i-1,by omega⟩
        rw [sum_eq_single_of_mem l (mem_univ _) ?_]
        · rw [ite_eq_left ((last_iff _ _ _).mpr (by simp [l]; omega))]
          rfl
        · intro a _ ne
          apply ite_eq_right
          intro eq
          have e := (last_iff h D ⟨i,a⟩).mp eq
          change a.val + 1 = h i at e
          exact ne (Fin.ext (by dsimp [l]; omega))
    · rw [dite_eq_right hi]
      have e : IsEmpty (Fin (h i)) := ⟨fun j => by have := j.isLt; omega⟩
      simp

/-- Number of basic-side endpoints, one unit for each external singleton.
For a genuine nonzero shell cofactor this is obtained by counting one
term. The first position is the outside bud, opposite the inside tip. -/
def LocalSides (x : I → Selection n → E) (g : Fin n → I)
    (s : Selection n) (b : Coord I E r → ℕ) [Zero E] : Prop :=
  ∀ i (P : Selection n), P ⊆ block g i → 0 < P.card → x i P ≠ 0 →
    b (inl i) + b (inr (inl (i,P.card-1,x i P))) + P.card =
      1 + 2 * (P ∩ s).card

section
open UMP.Shell.ChainWidth UMP.Frozen
variable {W : Type} [DecidableEq W] [Fintype W] {M : Finset (W × W)}
    {H : Finset W} {b : W → Bool} {S : Support W} {e p : W × W}

/-- Bud and exit are counted using the actual term, even when the
opposite side is empty. -/
theorem localSides_of_term (cover : S.Covers) (mat : Matches S.vertices M)
    (out : ∀ x ∈ S.singles, x ∉ H) (whole : ∀ q ∈ S.real, ¬ Cross H q)
    (split : UMP.Frozen.boundary H S.dummy = 1) (one : UMP.Frozen.boundary H M = 1)
    (bi : ∀ q ∈ interior H M, b q.1 ≠ b q.2) (aux : ∀ q ∈ S.dummy, b q.1 ≠ b q.2)
    (mono : ∀ q ∈ S.real, b q.1 = b q.2)
    (m : e ∈ M) (xe : Cross H e) (mp : p ∈ S.dummy) (xp : Cross H p) :
    (1 - bit b (exposed H p)) + bit b (exposed H e) + (interior H S.real).card =
      1 + 2 * (side b H S.real).card := by
  have := count_term cover mat out whole split one bi aux mono m xe mp xp
  have := bit_bound b (exposed H p)
  omega

end

/-- Evaluate a site on *all* slots. We only sum over those retained by
the forced-edge contraction. -/
def valueAt (x : I → Selection n → E) (g : Fin n → I) (h : I → ℕ)
    (D : Finset (Fin r)) (Q : Selection n) (b : Coord I E r → ℕ) :
    Shell.Chain.V (Slots h) (↥D) → ℕ
  | inl j => b (inl j.1)
  | inr (inl j) => b (inr (inl (j.1,j.2.val,x j.1 (part g Q j.1))))
  | inr (inr v) => b (inr (inr v.val))

variable {B : Table I E F r} {x : I → Selection n → E} {g : Fin n → I}
    {s Q : Selection n} {b : Coord I E r → ℕ} {D : Finset (Fin r)}
    [AddCommGroup E] [Module F E]

theorem exit_ne (law : Law B)
    (hn : (boundary B x g (size g Q) D Q).det ≠ 0) (i : I)
    (hi : 0 < size g Q i) : x i (part g Q i) ≠ 0 := by
  obtain ⟨L,lin⟩ := law.rows
  intro zero
  apply hn
  apply Matrix.det_eq_zero_of_row_eq_zero (top D i hi)
  intro j
  change B (inr (inl (i,size g Q i - 1,x i (part g Q i)))) _ = 0
  rw [lin,zero,map_zero]

/-- Adding the number of real pairs makes the identity sign-free over ℕ. -/
theorem ends_count (law : Law B) (localCount : LocalSides x g s b)
    (single : ∀ z : Fin r, b (inr (inr z)) = 1)
    (hn : (boundary B x g (size g Q) D Q).det ≠ 0) :
    (∑ u : Ends (size g Q) D, b (site x g (size g Q) D Q u)) + Q.card =
      (∑ i, if 0 < size g Q i then 1 else 0) + 2 * (Q ∩ s).card + D.card := by
  let f := valueAt x g (size g Q) D Q b
  have val (u : Ends (size g Q) D) : b (site x g (size g Q) D Q u) = f u.val := by
    rcases u with ⟨a|a|a,_⟩ <;> rfl
  simp only [val]
  have extSum : (∑ v : ↥D, f (inr (inr v))) = D.card := by
    simp [f,valueAt,single]
  rw [ends_sum,extSum,add_right_comm,← volume g Q,← volume g (Q ∩ s),
    mul_sum,← sum_add_distrib,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  have e : size g (Q ∩ s) i = (part g Q i ∩ s).card := by
    simp only [size,part,inter_right_comm]
  rw [e]
  by_cases hi : 0 < size g Q i
  · rw [dite_eq_left hi,ite_eq_left hi]
    exact localCount i _ inter_subset_right hi (exit_ne law hn i hi)
  · rw [dite_eq_right hi,ite_eq_right hi]
    have le := card_le_card (inter_subset_left : part g Q i ∩ s ⊆ part g Q i)
    unfold size at hi ⊢
    omega

theorem ends_card (h : I → ℕ) (D : Finset (Fin r)) :
    Fintype.card (Ends h D) = 2 * (∑ i, if 0 < h i then 1 else 0) + D.card := by
  have e := ends_sum h D (fun _ => 1)
  simp only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_one] at e
  rw [e,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  split <;> omega

variable {j a : ℕ}

/-- Nonzero ⇒ the dimension equation. This includes the zero-volume case.
We only need binary-side complementarity on nonzero contacts. -/
theorem boundary_count (law : Law B) (localCount : LocalSides x g s b)
    (single : ∀ z : Fin r, b (inr (inr z)) = 1)
    (bi : Complementary 1 b B)
    (num : D.card = 2*j)
    (hn : (boundary B x g (size g Q) D Q).det ≠ 0) :
    (s ∆ Q).card = s.card + j := by
  have total := ends_count law localCount single hn
  have balance := bi.balance _ _ hn
  rw [ends_card,mul_one] at balance
  have left := card_sdiff_add_card_inter s Q
  have right := card_sdiff_add_card_inter Q s
  rw [inter_comm] at left
  rw [Finset.symmDiff_def,card_union_of_disjoint]
  · omega
  · simp only [disjoint_left,mem_sdiff]
    tauto

theorem boundary_singular (law : Law B) (localCount : LocalSides x g s b)
    (single : ∀ z : Fin r, b (inr (inr z)) = 1)
    (bi : Complementary 1 b B) (num : D.card = 2*j)
    (bad : (s ∆ Q).card ≠ s.card + j) :
    (boundary B x g (size g Q) D Q).det = 0 := by
  by_contra hn
  exact bad (boundary_count law localCount single bi num hn)

theorem boundary_shape (law : Law B) (localCount : LocalSides x g s b)
    (single : ∀ z : Fin r, b (inr (inr z)) = 1)
    (bi : Complementary 1 b B) (num : D.card = 2*j)
    (vol : Q.card = j*(2*a+1))
    (hn : (boundary B x g (size g Q) D Q).det ≠ 0) :
    PhaseLink.Shape s (s ∆ Q) a j := by
  refine ⟨boundary_count law localCount single bi num hn,?_⟩
  rw [distance_card,symmDiff_symmDiff_cancel_left,vol]

variable {A : PairMatrix F r n} {Z : Finset (Fin r)}

omit [AddCommGroup E] in
theorem pivot_shape (h : Completed A s Z)
    (num : (Z \ D).card = 2*j)
    (vol : Q.card = j*(2*a+1))
    (p : PivotOK h (s ∆ Q) D) :
    PhaseLink.Shape s (s ∆ Q) a j := by
  obtain ⟨sub,base⟩ := (pivot_iff h).mp p
  constructor
  · have := base.2
    have := h.2
    have := card_le_card sub
    rw [card_sdiff_of_subset sub] at num
    omega
  · rw [distance_card,symmDiff_symmDiff_cancel_left,vol]

/-- A violation of the *unrestricted* contract would already be witnessed
on a square frozen minor. Includes the case of cancellation to zero. -/
theorem contract_failure_frame [DecidableEq F] {N k : ℕ} {t : State (PhaseLink.Node n r N) F}
    {u v : PhaseLink.Node n r N}
    (h : Completed A s (Blocks.active A s))
    (bound : 2*n ≤ N) (hit : (Reverse.execute A s N k).1 = .hit t a u v)
    (law : Law B) (localCount : LocalSides x g s b)
    (single : ∀ z : Fin r, b (inr (inr z)) = 1)
    (bi : Complementary 1 b B)
    (failed : ¬ Contracts B g x h a) :
    ∃ (j : ℕ) (D : Finset (Fin r)) (Q : Selection n),
      D ⊆ Blocks.active A s ∧ D.card = 2*j ∧ Q.card = j*(2*a+1) ∧
      PhaseLink.Shape s (s ∆ Q) a j ∧
      ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
        (L : UMP.Frozen.Selection (PhaseLink.Node n r N) J)
        (S : UMP.Frozen.Support (PhaseLink.Node n r N)),
        PhaseLink.Frame A s (s ∆ Q) D t a j L S ∧
        ¬ ((L.minor t.A).det ≠ 0 ↔ (boundary B x g (size g Q) D Q).det ≠ 0) := by
  unfold Contracts Reads at failed
  simp only [not_forall] at failed
  obtain ⟨j,W,sub,num,Q,vol,_,rfl,fail⟩ := failed
  have sh : PhaseLink.Shape s (s ∆ Q) a j := by
    by_cases p : PivotOK h (s ∆ Q) W
    · exact pivot_shape h num vol p
    apply boundary_shape law localCount single bi num vol
    exact of_not_not fun no => fail ⟨(p · |>.elim),fun z => (no z).elim⟩
  obtain ⟨J,iJ,dJ,L,S,frame⟩ := PhaseLink.materialize h.independent bound hit sh
    sdiff_subset num
  refine ⟨j,_,Q,sdiff_subset,num,vol,sh,J,iJ,dJ,L,S,frame,?_⟩
  rw [frame.test,Finset.sdiff_sdiff_eq_self sub]
  rwa [pivot_iff,and_iff_right sub] at fail

end UMP.HI.Face.Stair
