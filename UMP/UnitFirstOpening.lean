import UMP.UnitFirstArrays
import UMP.UnitOne

/-! # First-phase and length-three initialization in one Code execution

The first phase is evaluated once. Its selected bits and packed dictionary
are retained together with both numerical rectangles. All references to a
completed basis and to the deterministic reference greedy pass are
specifications of the returned arrays.
-/
namespace UMP.UnitFirst
open UnitCost Dictionary Dictionary.Three Dictionary.Three.Batch Virtual Augment
open Root.UnitStep.Stack
variable {F : Type} [Field F] [DecidableEq F] {q k r n : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {R : Rect.Seed F q k} {hq : 2 ≤ q} {A : PairMatrix F r n}

def opening (R : Rect.Seed F q k) (hq : 2 ≤ q) : Code F Unit (Encoded F × Tables F) :=
  .pipe (.firstPhase R hq) (.both .arg tabulate)

theorem opening_spec (T : Stored.Packed F s Z) (h : Completed A s Z)
    (ad : Admissible A) (e : (UnitOne.run R hq A).1 = encode s Z T) :
    let z := (opening R hq).run A ()
    z.1 = (encode s Z T,rowsOf T) ∧
    asBank s Z z.1.2 = (Indexed.indexedBank T).1 ∧
    z.2 ≤ (UnitOne.run R hq A).2 + 1003 * (n*2)*r := by
  obtain ⟨eq,c⟩ := tabulate_spec A T h ad
  have hr := ad.1
  have hn : 0 < n := by
    have : r ≤ 2*n := by simpa [ad.2,Nat.mul_comm] using Matrix.rank_le_card_width A
    omega
  simp only [opening,Code.run,e,eq,asBank_rowsOf,Indexed.indexedBank_eq,true_and]
  nlinarith [Nat.mul_pos hn hr]

variable {C ε : ℝ}

theorem opening_uniform (rate : Rate R hq C ε) (hc : 0 < C) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ r n : ℕ, ∀ (A : PairMatrix F r n) (ha : Admissible A),
      let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
      let t := UnitBatch.Dense.finish p R hq A
      let z := (opening R hq).run A ()
      z.1 = (encode t.chosen t.active t.table,rowsOf t.table) ∧
      UnitBatch.Result A t ∧
      asBank t.chosen t.active z.1.2 = (Indexed.indexedBank t.table).1 ∧
      ((z.2+t.work : ℕ):ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2+ε) := by
  obtain ⟨K,hK,h⟩ := UnitOne.uniform rate hc he.le
  refine ⟨K+1003,by positivity,?_⟩
  intro r n A ha p t z
  obtain ⟨eq,good,amt⟩ := h r n A ha
  obtain ⟨basis,_⟩ := good.2.2
  obtain ⟨out,banks,c⟩ := opening_spec t.table basis ha eq
  refine ⟨out,good,banks,?_⟩
  have hr := ha.1
  have le : z.2 + t.work ≤ ((UnitOne.run R hq A).2 + t.work) + 1003*(n*2)*r := by
    change z.2 ≤ _ at c
    omega
  have lower : (1:ℝ) ≤ Real.sqrt (r:ℝ) * (r:ℝ)^ε :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by exact_mod_cast hr))
      (Real.one_le_rpow (by exact_mod_cast hr) he.le)
  have extra : (↑(1003*(n*2)*r):ℝ) ≤
      1003*(↑(n*2):ℝ)*r*Real.sqrt r*(r:ℝ)^ε := by
    rw [mul_assoc (1003*_*(r:ℝ))]
    exact le_trans (by push_cast; exact le_rfl)
      (le_mul_of_one_le_right (by positivity) lower)
  refine (Nat.cast_le.mpr le).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add amt extra).trans_eq ?_
  rw [Nat.mul_comm n 2,Real.rpow_add (by positivity : (0:ℝ) < r),
    show (3:ℝ)/2 = 1+1/2 by norm_num,
    Real.rpow_add (by positivity : (0:ℝ) < r),Real.rpow_one,← Real.sqrt_eq_rpow]
  ring

/-- A uniform bound on construction of the initial greedy solution,
the entire fundamental table and all entries of the next two panels.
No field-dependent callbacks or externally supplied cost bounds. -/
theorem opening_fixed (F : Type) [Field F] [DecidableEq F] [Fintype F]
    {ε : ℝ} (he : 0 < ε) :
    ∃ (p : Code F Unit (Encoded F × Tables F)) (K : ℝ), 0 < K ∧
    ∀ r n : ℕ, ∀ (A : PairMatrix F r n), Admissible A →
      let z := p.run A ()
      (∃ (s : Selection n) (Z : Finset (Fin r)) (T : Stored.Packed F s Z)
          (basis : Completed A s Z),
        s = (UnitPhase.first A).2 ∧ Blocked A s ∧
        z.1.1 = encode s Z T ∧ Stored.unpack T = fundamental basis ∧
        asBank s Z z.1.2 = startBank (fundamental basis)) ∧
      (z.2:ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2+ε) := by
  obtain ⟨q,k,hq,R,C,hC,rate⟩ := rate_exists F he
  obtain ⟨K,hK,h⟩ := opening_uniform rate hC he
  refine ⟨opening R hq,K,hK,?_⟩
  intro r n A ha z
  let p := plan (n*2) ha.1 (show 0 < rootUp r from Nat.succ_pos _)
  let t := UnitBatch.Dense.finish p R hq A
  obtain ⟨e,⟨first,blocked,⟨basis,b⟩⟩,banks,work⟩ := h r n A ha
  refine ⟨⟨t.chosen,t.active,t.table,basis,first.eq_first,blocked,congrArg Prod.fst e,b,?_⟩,
    (Nat.cast_le.mpr (Nat.le_add_right z.2 t.work)).trans work⟩
  rw [← b,← Indexed.indexedBank_eq]
  exact banks

end UMP.UnitFirst
