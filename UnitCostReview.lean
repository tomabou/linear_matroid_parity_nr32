import UMP

/-!
# Independent checks of both program statements

Run `lake env lean -DwarningAsError=true UnitCostReview.lean` after building UMP.
For the archive build use the package overrides described in VERIFICATION.md.

`checkCore` covers arbitrary fields with exact equality. `checkAll` checks
the finite-field program, including the charge for copying representatives.
Both statements expand independence and optimality, and compare the receipt
and the numerical buffer implementation with the same program evaluation.
-/

open UMP UMP.UnitCost

namespace UnitCostReview

/-- Cost, optimality and the itemized bill for an arbitrary evaluation. -/
theorem coreAgreement {F : Type} [Field F] [DecidableEq F] {r n h : ℕ}
    {K ε : ℝ} (p : Program F) (A : PairMatrix F r n)
    (bill : Receipt.Report (Array Bool)) (num : Sparse.Buffers F → Array Bool × ℕ)
    (sol : Solves p A (K * ((h:ℝ)+1)) ε)
    (sharp : ((p.run A ()).2:ℝ) ≤ K * (↑(2*n):ℝ) * UnitLater.rankFactor h r ε)
    (eq : Receipt.collapse bill = p.run A ())
    (buffers : ∀ b, ProbeCell.Room n r h b → ProbeCell.BoundedBy (num b) (p.run A ())) :
      let z := p.run A ()
      let s := Finset.univ.filter fun j : Fin n => z.1[j.val]? = some true
      z.1.size = n ∧
      (LinearIndependent F (fun x : ↥s × Bool => fun i => A i (x.1.val, x.2)) ∧
        ∀ t : Finset (Fin n),
          LinearIndependent F (fun x : ↥t × Bool => fun i => A i (x.1.val, x.2)) →
          t.card ≤ s.card) ∧
      (z.2 : ℝ) ≤ K * ((h:ℝ) + 1) * (↑(2*n) : ℝ) * (r : ℝ)^((3 : ℝ)/2 + ε) ∧
      (z.2 : ℝ) ≤ K * (↑(2*n) : ℝ) *
        ((r:ℝ)^((3:ℝ)/2+ε) + (h:ℝ)*r*Real.sqrt r) ∧
      bill.1 = z.1 ∧ (bill.2.map Prod.snd).sum = z.2 ∧
      (∀ (k : Receipt.Kind) (v : ℕ), (k,v) ∈ bill.2 → v ≤ z.2) ∧
      (∀ take : Receipt.Kind → Bool,
        Receipt.subtotal take bill.2 + Receipt.subtotal (fun k => !take k) bill.2 = z.2) ∧
      (∀ (a : Array ℕ) (b : Array (ℕ × F)),
        let W := 2*n+r+2*(2*n+r+1)
        W*W ≤ a.size →
        2250000*(h+1)*(n*r) + 600000*(n*r) ≤ b.size →
        let y := num (a,b)
        y.1 = z.1 ∧ y.2 ≤ z.2) := by
  intro z s
  have total : Receipt.amount bill.2 = z.2 := congrArg Prod.snd eq
  refine ⟨sol.1,sol.2.1,sol.2.2,sharp,congrArg Prod.fst eq,total,?_,?_,?_⟩
  · intro k v hk
    exact (Receipt.component _ k v hk).trans_eq total
  · intro take
    exact (Receipt.partition_sum take _).trans total
  · intro a b W wa wb
    exact buffers (a,b) ⟨wa,wb⟩

/-- The uncompressed core returns an optimal mask at the stated cost.
The receipt and the two-buffer implementation refer to the same run. -/
theorem checkCore (F : Type) [Field F] [DecidableEq F] (ε : ℝ) (he : 0 < ε) :
    ∃ (q d : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q d) (K : ℝ), 0 < K ∧
    ∀ r n : ℕ, ∀ A : Matrix (Fin r) (Fin n × Bool) F,
      (0 < r ∧ A.rank = r) →
      let p := Complete.core R hq
      let z := p.run A ()
      let s := Finset.univ.filter fun j : Fin n => z.1[j.val]? = some true
      let bill := Receipt.process R hq A
      let h := Nat.log 2 n / r
      z.1.size = n ∧
      (LinearIndependent F (fun x : ↥s × Bool => fun i => A i (x.1.val, x.2)) ∧
        ∀ t : Finset (Fin n),
          LinearIndependent F (fun x : ↥t × Bool => fun i => A i (x.1.val, x.2)) →
          t.card ≤ s.card) ∧
      (z.2 : ℝ) ≤ K * ((h:ℝ) + 1) * (↑(2*n) : ℝ) * (r : ℝ)^((3 : ℝ)/2 + ε) ∧
      (z.2 : ℝ) ≤ K * (↑(2*n) : ℝ) *
        ((r:ℝ)^((3:ℝ)/2+ε) + (h:ℝ)*r*Real.sqrt r) ∧
      bill.1 = z.1 ∧ (bill.2.map Prod.snd).sum = z.2 ∧
      (∀ (k : Receipt.Kind) (v : ℕ), (k,v) ∈ bill.2 → v ≤ z.2) ∧
      (∀ take : Receipt.Kind → Bool,
        Receipt.subtotal take bill.2 + Receipt.subtotal (fun k => !take k) bill.2 = z.2) ∧
      (∀ (a : Array ℕ) (b : Array (ℕ × F)),
        let W := 2*n+r+2*(2*n+r+1)
        W*W ≤ a.size →
        2250000*(h+1)*(n*r) + 600000*(n*r) ≤ b.size →
        let y := ProbeCell.core A R hq (a,b)
        y.1 = z.1 ∧ y.2 ≤ z.2) := by
  obtain ⟨q,d,hq,R,K,hK,work⟩ := Complete.core_certified F ε he
  refine ⟨q,d,hq,R,K,hK,?_⟩
  intro r n A ad
  have c := work _ r n A ad (UnitSearch.fits_widthIndex ad.1)
  exact coreAgreement (h := UnitSearch.widthIndex n r) (K := K) (ε := ε)
    (Complete.core R hq) A (Receipt.process R hq A) (ProbeCell.core A R hq)
    c.solves c.additive c.account c.buffers

/-- Rebinding and explicit scalar tabulation agree, even for out-of-range indices. -/
theorem rebind {F X Y : Type} [Field F] [DecidableEq F] {r n : ℕ}
    (A : PairMatrix F r n) (m : ℕ) (ix : Array ℕ) (p : Code F X Y) (x : X) :
    let t := Reindex.copy.run A (m,ix)
    let u := p.run (ProbeCell.asInput r m t.1) x
    (Code.onPairs p).run A ((m,ix),x) = (u.1,t.2+u.2+4) := by
  dsimp only
  rw [ProbeCell.copy_view]
  exact Reindex.run A m ix p x

/-- The finite-field wrapper encloses both sweeps and the continuation. -/
theorem form {F : Type} [Field F] [DecidableEq F] {q d m : ℕ} (R : Rect.Seed F q d)
    (hq : 2 ≤ q) (L : UnitAlphabet.Letters F m) :
    Complete.program L R hq = Split.wrap L (Prefix.resume R hq (Complete.more R hq)) := rfl

/-- The total includes grouping, the two-column copy and outer control. -/
theorem copy_low {F : Type} [Field F] [DecidableEq F] {q d m r n : ℕ} (R : Rect.Seed F q d)
    (hq : 2 ≤ q) (A : PairMatrix F r n) (L : UnitAlphabet.Letters F m) :
    let a := (Split.directory L).run A ()
    a.2 + (3 + a.1.1 * (6 + 35*r)) + 26 ≤ ((Complete.program L R hq).run A ()).2 := by
  have copied := Receipt.scalar_budget R hq A L
  simp only [Reindex.copy_run,copyFee] at copied
  exact copied

/-- Connect the numerical output and charges to the original parity instance. -/
theorem agreement {F : Type} [Field F] [Fintype F] [DecidableEq F] {r n : ℕ}
    {K ε : ℝ} (p : Program F) (A : PairMatrix F r n)
    (bill : Receipt.Report (Array Bool)) (reduced : Positions.State × ℕ)
    (num : Sparse.Buffers F → Array Bool × ℕ)
    (sol : Solves p A K ε)
    (pay : reduced.2 + (3 + reduced.1.1 * (6 + 35*r)) + 26 ≤ (p.run A ()).2)
    (eq : Receipt.collapse bill = p.run A ())
    (buffers : ∀ b, ProbeCell.Room n r (Fintype.card F) b →
       ProbeCell.BoundedBy (num b) (p.run A ())) :
      let z := p.run A ()
      let s := Finset.univ.filter fun j : Fin n => z.1[j.val]? = some true
      z.1.size = n ∧
      (LinearIndependent F (fun x : ↥s × Bool => fun i => A i (x.1.val, x.2)) ∧
        ∀ t : Finset (Fin n),
          LinearIndependent F (fun x : ↥t × Bool => fun i => A i (x.1.val, x.2)) →
          t.card ≤ s.card) ∧
      (z.2 : ℝ) ≤ K * (↑(2*n) : ℝ) * (r : ℝ)^((3 : ℝ)/2 + ε) ∧
      reduced.2 + (3 + reduced.1.1 * (6 + 35*r)) + 26 ≤ z.2 ∧
      bill.1 = z.1 ∧ (bill.2.map Prod.snd).sum = z.2 ∧
      (∀ (k : Receipt.Kind) (v : ℕ), (k,v) ∈ bill.2 → v ≤ z.2) ∧
      (∀ take : Receipt.Kind → Bool,
        Receipt.subtotal take bill.2 + Receipt.subtotal (fun k => !take k) bill.2 = z.2) ∧
      (∀ (a : Array ℕ) (b : Array (ℕ × F)),
        let W := UnitSearch.width n r (2*n+r)
        W*W ≤ a.size →
        2250000*(Fintype.card F+1)*(n*r) + 600000*(n*r) ≤ b.size →
        let y := num (a,b)
        y.1 = z.1 ∧ y.2 ≤ z.2) := by
  intro z s
  have total : Receipt.amount bill.2 = z.2 := congrArg Prod.snd eq
  refine ⟨sol.1,sol.2.1,sol.2.2,pay,congrArg Prod.fst eq,total,?_,?_,?_⟩
  · intro k v hk
    exact (Receipt.component _ k v hk).trans_eq total
  · intro take
    exact (Receipt.partition_sum take _).trans total
  · intro a b W wa wb
    exact buffers (a,b) ⟨wa,wb⟩

/-- The finite-field algorithm uses a single tensor and enumeration for all inputs. -/
theorem checkAll (F : Type) [Field F] [Fintype F] [DecidableEq F] (ε : ℝ) (he : 0 < ε) :
    ∃ (q d : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q d)
      (L : UnitAlphabet.Letters F (Fintype.card F)) (K : ℝ), 0 < K ∧
    ∀ r n : ℕ, ∀ A : Matrix (Fin r) (Fin n × Bool) F,
      (0 < r ∧ A.rank = r) →
      let p := Complete.program L R hq
      let z := p.run A ()
      let s := Finset.univ.filter fun j : Fin n => z.1[j.val]? = some true
      let bill := Receipt.bill R hq A L
      let reduced := (Split.directory L).run A ()
      z.1.size = n ∧
      (LinearIndependent F (fun x : ↥s × Bool => fun i => A i (x.1.val, x.2)) ∧
        ∀ t : Finset (Fin n),
          LinearIndependent F (fun x : ↥t × Bool => fun i => A i (x.1.val, x.2)) →
          t.card ≤ s.card) ∧
      (z.2 : ℝ) ≤ K * (↑(2*n) : ℝ) * (r : ℝ)^((3 : ℝ)/2 + ε) ∧
      reduced.2 + (3 + reduced.1.1 * (6 + 35*r)) + 26 ≤ z.2 ∧
      bill.1 = z.1 ∧ (bill.2.map Prod.snd).sum = z.2 ∧
      (∀ (k : Receipt.Kind) (v : ℕ), (k,v) ∈ bill.2 → v ≤ z.2) ∧
      (∀ take : Receipt.Kind → Bool,
        Receipt.subtotal take bill.2 + Receipt.subtotal (fun k => !take k) bill.2 = z.2) ∧
      (∀ (a : Array ℕ) (b : Array (ℕ × F)),
        let W := UnitSearch.width n r (2*n+r)
        W*W ≤ a.size →
        2250000*(Fintype.card F+1)*(n*r) + 600000*(n*r) ≤ b.size →
        let y := ProbeCell.run A R hq L (a,b)
        y.1 = z.1 ∧ y.2 ≤ z.2) := by
  obtain ⟨q,d,hq,R,L,K,hK,h⟩ := Complete.certified F ε he
  refine ⟨q,d,hq,R,L,K,hK,?_⟩
  intro r n A ad
  have c := h r n A ad
  exact agreement (Complete.program L R hq) A (Receipt.bill R hq A L)
    ((Split.directory L).run A ()) (ProbeCell.run A R hq L)
    c.solves (copy_low R hq A L) c.account c.buffers

example (ε : ℝ) (he : 0 < ε) : UMP.AnyFieldSpec ℝ ε := UMP.real_core ε he
example : UMP.UnitCost.Target := UMP.deterministic_unit_cost

#print axioms UMP.UnitCost.Complete.core_certified
#print axioms UMP.any_field_core
#print axioms UMP.real_core
#print axioms coreAgreement
#print axioms checkCore
#print axioms rebind
#print axioms form
#print axioms copy_low
#print axioms agreement
#print axioms checkAll
#print axioms UMP.UnitCost.Panel.schedule
#print axioms UMP.UnitCost.ProbeCell.uniform
#print axioms UMP.UnitCost.Complete.certified
#print axioms UMP.deterministic_unit_cost

end UnitCostReview
