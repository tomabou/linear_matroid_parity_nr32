import UMP.UnitHandoff

/-!
# Uniform solution using the actual restored output of Code

The report does not count the still abstract portions of a search,
wall construction or arbitrary-depth root updates. In particular,
this function is not registered as a constructor of UnitCost.Code.
-/
namespace UMP.UnitCost.Handoff
open Virtual Augment Dictionary Dictionary.Three Root.UnitStep.Stack
open HI HI.Face.Stair.Logged HI.Face.Stair.Logged.Compact
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {q k r n : ℕ} {ε B : ℝ}
    {R : Rect.Seed F q k} {hq : 2 ≤ q} {A : PairMatrix F r n}

def run (R : Rect.Seed F q k) (hq : 2 ≤ q) (A : PairMatrix F r n) : Report :=
  let x := (Prefix.prepare R hq).run A ()
  let b := Prefix.stop.run A x.1
  let w := x.2+b.2+2
  if b.1 then
    let m := Front.mask.run A x.1
    ⟨m.1,w,0,0,m.2,0⟩
  else finish R hq A x.1 w

omit [DecidableEq F] in
theorem extra (ad : Admissible A) {x y z : ℕ}
    (le : x+y ≤ 200*(n+r+1))
    (fee : z ≤ (longLayer r - 2 + (r/2+1))*(11424*n)) (he : 0 < ε) :
    ((x+y+z:ℕ):ℝ) ≤ 20000 * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2+ε) := by
  have hr := ad.1
  have dim : r ≤ 2*n := by simpa [ad.2,Nat.mul_comm] using Matrix.rank_le_card_width A
  have hn : 0 < n := by omega
  have calls : longLayer r - 2 + (r/2+1) ≤ 2*r := by
    have := Nat.sqrt_le_self (r-1)
    unfold longLayer
    omega
  have bound : x+y+z ≤ 20000*(2*n)*r := by
    have a := fee.trans (Nat.mul_le_mul_right _ calls)
    have b := Nat.le_mul_of_pos_left r hn
    have c := Nat.le_mul_of_pos_right n hr
    nlinarith only [a,b,c,le,hr]
  refine (Nat.cast_le.mpr bound).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  have base : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le base (by linarith))
    (by positivity)

omit [DecidableEq F] in
theorem early {x : Front.State F}
    {t : UnitBatch.Output F r n} {v : Batch.Output F r n}
    (m : Prefix.Matches v x) (one : UnitBatch.Result A t)
    (three : Batch.Result A t.chosen t.active v) (done : ¬Prefix.Hard r x) :
    x.2.1.1.size = n ∧ ∃ l, Route A ∅ l (selected n x.2.1.1) := by
  obtain ⟨sz,_,_,opt⟩ := Prefix.quality (t := t) m three
  obtain ⟨l,seg,_,_⟩ := three.1
  have no := mt (Prefix.hard_iff m three).mpr done
  rw [m.2.2.1,m.2.2.2.2] at opt
  have best : Optimal A v.chosen := opt (by omega)
  have halt := Route.halt best.1 ((optimal_iff_no_gain best.1).mp best)
  have tail := seg.join halt
  obtain ⟨_,start⟩ := one.1.prefix (independent_empty A)
  rw [m.2.2.2.2]
  exact ⟨sz,_,start.join tail⟩

/-- The input, tensor, output and report refer to a single run. Covered
work includes the whole prefix, transfer, fork exits, all dictionary
restorations and final mask. The remaining work is not bounded here. -/
theorem uniform (F : Type) [Field F] [DecidableEq F]
    (ε : ℝ) (he : 0 < ε) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k) (K : ℝ), 0 < K ∧
    ∀ r n : ℕ, ∀ (A : PairMatrix F r n), Admissible A →
      let y := run R hq A
      y.bits.size = n ∧ Optimal A (selected n y.bits) ∧
      (∃ l, Route A ∅ l (selected n y.bits)) ∧
      (y.covered:ℝ) ≤ K * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2+ε) := by
  obtain ⟨q,k,hq,R,C,pos,rate⟩ := rate_exists F (half_pos he)
  obtain ⟨B,hB,beg⟩ := Prefix.uniform rate pos he
  obtain ⟨L,hL,rep⟩ := scalarLoop_absorb pos (half_pos he).le (half_lt_self he)
  refine ⟨q,k,hq,R,B+L+20000,by positivity,?_⟩
  intro r n A ad
  let p := plan (n*2) ad.1 (show 0 < rootUp r from Nat.succ_pos _)
  let t := UnitBatch.Dense.finish p R hq A
  let x := (Prefix.prepare R hq).run A ()
  let b := Prefix.stop.run A x.1
  obtain ⟨m,one,three,opening⟩ := beg r n A ad
  obtain ⟨guard,decision⟩ := Prefix.stop_spec A x.1
  change b.2 ≤ 35 at guard
  have start : (↑(x.2+60:ℕ):ℝ) ≤ B * (↑(2*n):ℝ) * (r:ℝ)^((3:ℝ)/2+ε) := opening
  unfold run
  dsimp only
  rw [add_mul,add_mul,add_mul B,add_mul (B*_)]
  split
  · rename_i h
    have no : ¬Prefix.Hard r x.1 := fun e => Bool.noConfusion (h.symm.trans (decision.mpr e))
    obtain ⟨sz,l,path⟩ := early m one three no
    simp only [Front.mask,Code.run,Report.covered]
    refine ⟨sz,path.optimal,⟨l,path⟩,?_⟩
    refine ((Nat.cast_le.mpr ?_).trans start).trans ?_
    · change x.2+b.2+2+0+0+5+0 ≤ x.2+60
      omega
    · exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · let w := x.2+b.2+2
    let y := finish R hq A x.1 w
    obtain ⟨sz,⟨l,path⟩,eq,bridge,forks,cost⟩ :=
      finish_spec (t := t) ad m one three rate pos (half_pos he).le w
    refine ⟨sz,path.optimal,⟨l,path⟩,?_⟩
    have combined := add_le_add (add_le_add start (cost.trans (rep ad.1))) (extra ad bridge forks he)
    rw [← Nat.cast_add,← Nat.cast_add] at combined
    refine (Nat.cast_le.mpr ?_).trans combined
    change y.covered ≤ x.2+60+y.repair+(y.transfer+y.output+y.exits)
    change y.opening = w at eq
    unfold Report.covered
    unfold w at eq
    omega

end UMP.UnitCost.Handoff
