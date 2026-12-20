import UMP.UnitWidth
import UMP.UnitReceiptProgram
import UMP.UnitCellUniform

/-!
# Deterministic linear matroid parity over arbitrary and fixed finite fields

`any_field_core` uses the uncompressed program on all inputs.
`real_core` specializes this arithmetic theorem to exact real numbers.
`deterministic_unit_cost` uses the same core on representatives over a
fixed finite field. The two certifications tie optimality, the cost,
the itemized account, and the implementation of the numerical array
to the same evaluation for each of the two programs.
-/
namespace UMP.UnitCost

namespace Receipt

def subtotal (take : Kind → Bool) (l : List Line) :=
  amount (l.filter fun x => take x.1)

theorem partition_sum (take : Kind → Bool) (l : List Line) :
    subtotal take l + subtotal (fun k => !take k) l = amount l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨k,x⟩ := e
    simp only [subtotal] at ih ⊢
    cases t : take k <;> simp only [List.filter_cons,t,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false,amount_cons] <;> omega

theorem cost_eq {X : Type} {x : Report X} {z : X × ℕ}
    (h : collapse x = z) : amount x.2 = z.2 := congrArg Prod.snd h

end Receipt

variable {F : Type} [Field F] [DecidableEq F] {q d n r m : ℕ}
    {hq : 2 ≤ q} {R : Rect.Seed F q d} {L : UnitAlphabet.Letters F m}
    {A : PairMatrix F r n} {K ε : ℝ}

/-- The uncompressed program. The parameter `h` bounds sorting and
class movements in the analysis. It does not occur in the program. -/
structure CoreCertified (R : Rect.Seed F q d) (hq : 2 ≤ q)
    (A : PairMatrix F r n) (h : ℕ) (K ε : ℝ) : Prop where
  solves : Solves (Complete.core R hq) A (K * ((h:ℝ)+1)) ε
  additive : (((Complete.core R hq).run A ()).2:ℝ) ≤
    K * (↑(2*n):ℝ) * UnitLater.rankFactor h r ε
  account : Receipt.collapse (Receipt.process R hq A) = (Complete.core R hq).run A ()
  buffers : ∀ b : Sparse.Buffers F, ProbeCell.Room n r h b →
    ProbeCell.BoundedBy (ProbeCell.core A R hq b) ((Complete.core R hq).run A ())

theorem CoreCertified.costs {h : ℕ} (a : CoreCertified R hq A h K ε)
    (take : Receipt.Kind → Bool) :
    let es := (Receipt.process R hq A).2
    let t := Receipt.subtotal take es + Receipt.subtotal (fun c => !take c) es
    t = ((Complete.core R hq).run A ()).2 ∧
      (t : ℝ) ≤ K * (↑(2*n):ℝ) * UnitLater.rankFactor h r ε := by
  intro es t
  have actual : t = ((Complete.core R hq).run A ()).2 :=
    (Receipt.partition_sum take es).trans (Receipt.cost_eq a.account)
  exact ⟨actual,(Nat.cast_le.mpr actual.le).trans a.additive⟩

/-- All dimensions and all valid depth estimates share one tensor and K. -/
theorem Complete.core_certified (F : Type) [Field F] [DecidableEq F]
    (ε : ℝ) (he : 0 < ε) :
    ∃ (q d : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q d) (K : ℝ), 0 < K ∧
      ∀ h r n : ℕ, ∀ A : PairMatrix F r n, Admissible A →
        UnitSearch.FitsSize n r h → CoreCertified R hq A h K ε := by
  obtain ⟨q,d,hq,R,C,pos,rate⟩ := Root.UnitStep.Stack.rate_exists F (half_pos he)
  obtain ⟨K,hK,solve⟩ := Complete.core_uniform rate pos he
  refine ⟨q,d,hq,R,K,hK,?_⟩
  intro h r n A ad fit
  have bound := solve h r n A ad fit
  exact ⟨bound.solves ad.1 he hK,bound.2.2,Receipt.process_eq R hq A,
    fun _ room => room.core A R hq rate pos he ad fit⟩

/-- Every part uses the same tensor, alphabet, input and constant. -/
structure Certified (L : UnitAlphabet.Letters F m) (R : Rect.Seed F q d)
    (hq : 2 ≤ q) (A : PairMatrix F r n) (K ε : ℝ) : Prop where
  solves : Solves (Complete.program L R hq) A K ε
  account : Receipt.collapse (Receipt.bill R hq A L) = (Complete.program L R hq).run A ()
  buffers : ∀ b : Sparse.Buffers F, ProbeCell.Room n r m b →
    ProbeCell.BoundedBy (ProbeCell.run A R hq L b) ((Complete.program L R hq).run A ())

/-- An exact split of the billed expression, including the complement.
This applies, for example, to all the search, freeze and wall entries
together, or to the control overhead alone. -/
theorem Certified.costs (h : Certified L R hq A K ε) (take : Receipt.Kind → Bool) :
    let es := (Receipt.bill R hq A L).2
    let t := Receipt.subtotal take es + Receipt.subtotal (fun c => !take c) es
    t = ((Complete.program L R hq).run A ()).2 ∧
      (t : ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2+ε) := by
  intro es t
  have exact_fee : t = ((Complete.program L R hq).run A ()).2 :=
    (Receipt.partition_sum take es).trans (Receipt.cost_eq h.account)
  exact ⟨exact_fee,(Nat.cast_le.mpr exact_fee.le).trans h.solves.2.2⟩

theorem Complete.certified (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε : ℝ) (he : 0 < ε) :
    ∃ (q d : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q d)
      (L : UnitAlphabet.Letters F (Fintype.card F)) (K : ℝ), 0 < K ∧
      ∀ r n : ℕ, ∀ A : PairMatrix F r n, Admissible A → Certified L R hq A K ε := by
  obtain ⟨q,d,hq,R,L,K,hK,work⟩ := ProbeCell.uniform F ε he
  refine ⟨q,d,hq,R,L,K,hK,?_⟩
  intro r n A ad
  obtain ⟨solves,physical⟩ := work r n A ad
  refine ⟨solves,Receipt.bill_eq R hq A L,?_⟩
  intro b room
  obtain ⟨out,fee,_⟩ := physical b room
  exact ⟨out,fee⟩

end UMP.UnitCost

namespace UMP

/-- Theorem 1.1. Exact arithmetic and equality, without requiring a
finite field. One program works on unrestricted and bounded widths. -/
theorem any_field_core (F : Type) [Field F] [DecidableEq F]
    (ε : ℝ) (he : 0 < ε) : AnyFieldSpec F ε := by
  obtain ⟨q,d,hq,R,K,hK,work⟩ := UnitCost.Complete.core_certified F ε he
  refine ⟨UnitCost.Complete.core R hq,K,hK,?_,?_⟩
  · intro r n A ad
    have h := work _ r n A ad (UnitSearch.fits_widthIndex ad.1)
    exact ⟨h.solves,h.additive.trans (mul_le_mul_of_nonneg_left
      (UnitSearch.widthIndex_factor n r ε) (by positivity))⟩
  · intro c r n A ad hw
    exact (work c r n A ad (UnitSearch.fits_of_width_le ad.1 hw)).solves

/-- An exact arithmetic result. It makes no floating-point claim. -/
theorem real_core (ε : ℝ) (he : 0 < ε) : AnyFieldSpec ℝ ε :=
  any_field_core ℝ ε he

/-- Theorem 1.2. Over a fixed finite field the representative reduction
removes the width factor for every admissible input. -/
theorem deterministic_unit_cost : UnitCost.Target := by
  intro F _ _ _ ε he
  obtain ⟨q,d,hq,R,L,K,hK,work⟩ := UnitCost.Complete.certified F ε he
  exact ⟨UnitCost.Complete.program L R hq,K,hK,fun r n A ad => (work r n A ad).solves⟩

end UMP
