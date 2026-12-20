import UMP.UnitThreePass

/-! # Explicit cost bound for the two-panel pass -/
namespace UMP.Dictionary.Three.Batch.Indexed
open Root.UnitStep.Stack Finset HI.Carry Real Augment
variable {F : Type} [Field F] [DecidableEq F] {n r q k : ℕ}
    {s : Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {B δ : ℝ}

private theorem natural (o : Orders s Z) (vis hits : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (fresh : o.fresh.length ≤ n) (old : o.old.length ≤ 2*n)
    (width : o.old.length ≤ r) (sing : o.single.length ≤ r)
    (requests : o.requests.length ≤ n) (v : vis ≤ 2*r+4*n+20*n*r)
    (ht : hits ≤ r) :
    remaining s Z o vis hits ≤ 50000*(n*r)*(r.sqrt+1) := by
  have a : n ≤ n*r := Nat.le_mul_of_pos_right n hr
  have b : r ≤ n*r := Nat.le_mul_of_pos_left r hn
  have nr : 1 ≤ n*r := by omega
  have x := (Nat.mul_le_mul width fresh).trans_eq (Nat.mul_comm r n)
  have y := Nat.mul_le_mul fresh sing
  rw [Nat.mul_assoc 20] at v
  have v' : vis ≤ 26*(n*r) := by omega
  have init : setupBound s Z o ≤ 1000*(n*r) + scale r*(2*(n*r)) +
      (scale r+7)*(3*(n*r)) := by
    have f := Nat.mul_le_mul_left (scale r) (show o.old.length*o.fresh.length +
        o.fresh.length*o.single.length ≤ 2*(n*r) by omega)
    have g := Nat.mul_le_mul_left (scale r+7) (show o.fresh.length+o.old.length ≤ 3*(n*r) by omega)
    unfold setupBound
    omega
  have h : scanPrice o * hits ≤ (scale r+7)*(3*(n*r)) + 6*(n*r) := by
    have u := Nat.mul_le_mul (show o.fresh.length+o.old.length ≤ 3*n by omega) ht
    rw [Nat.mul_assoc] at u
    unfold scanPrice
    rw [Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ u) (Nat.mul_le_mul_left 6 (ht.trans b))
  unfold remaining
  calc
    _ ≤ (1000*(n*r)+scale r*(2*(n*r))+(scale r+7)*(3*(n*r))) +
        (180+scale r)*(26*(n*r))+74*(n*r)+(n*r)+
        ((scale r+7)*(3*(n*r))+6*(n*r)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add init (Nat.mul_le_mul_left _ v'))
        (Nat.mul_le_mul_left _ (requests.trans a))) nr) h
    _ ≤ _ := by
      unfold scale
      nlinarith only [Nat.zero_le (n*r),Nat.zero_le (n*r*r.sqrt)]

theorem extra_le (pos : 0 < B) (hr : 0 < r) {w : ℕ}
    (hw : w ≤ 50000*(n*r)*(r.sqrt+1)) :
    (w:ℝ) ≤ 100 * longCost n r B δ := by
  have lo : 1 ≤ √(r:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
  have x : (↑(r.sqrt+1:ℕ):ℝ) ≤ 2*√(r:ℝ)*Cost.logFactor r := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Cost.logFactor_ge_one hr))
    push_cast
    linarith [Real.nat_sqrt_le_real_sqrt (a := r)]
  rw [longCost,← mul_assoc]
  refine (Nat.cast_le.mpr hw).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul (by
    unfold perPanel
    push_cast
    linarith only [show 0 ≤ (n:ℝ)*r by positivity,
      show 0 ≤ B*(4*(r:ℝ))^δ*((n:ℝ)*r) by positivity]) x
    (by positivity) (by unfold perPanel; positivity)

theorem pass_le (seed : Rect.Seed F q k) (hq : 2 ≤ q) (m : Bank s Z F)
    (rate : Rate seed hq B δ) (pos : 0 < B) (ad : Admissible A) (h : Completed A s Z) :
    ((pass seed hq s Z m).2:ℝ) ≤ 100100 * longCost n r B δ := by
  let z := Dense.pass s Z m
  obtain ⟨p,l,t,v⟩ := lengths m
  have feesBound := fees_le seed hq m z.pivots rate pos ad h p l t
  have dim : r ≤ 2*n := by simpa [ad.2,Nat.mul_comm] using Matrix.rank_le_card_width A
  have size : s.card ≤ n := by simpa using card_le_univ s
  have hr := ad.1
  have rank := h.2
  have rows := (pairs_spec s).2.2
  have cost := natural (canonical s Z) z.visits z.pivots.length hr (by omega)
    (by simp [canonical,unused,card_sdiff_of_subset (subset_univ s)])
    (by simp only [canonical,rows]; omega) (by simp only [canonical,rows]; omega)
    (by simp [canonical,roots]; omega)
    (by simpa [canonical,centers] using size)
    (v.trans (budget_bound s Z rank)) (by unfold z; omega)
  refine (Nat.cast_le.mpr (pass_spec seed hq s Z m).2).trans ?_
  rw [Nat.cast_add,show (100100:ℝ) = 100+100000 by norm_num,add_mul]
  exact add_le_add (extra_le pos hr cost) feesBound

end UMP.Dictionary.Three.Batch.Indexed
