import UMP.UnitTriCommit
import UMP.UnitTriOrders
import UMP.CostLongBound

/-! # Joint numerical charge for the two stage-three buffers

The top panel and the bottom panel process the same successful paths.
Both include the incomplete final batch of deferred updates.
-/
namespace UMP.Dictionary.Three.Batch.Indexed
open Root.UnitStep.Stack Real Finset HI.Carry Augment
variable {F : Type} [Field F] [DecidableEq F] {n r q k : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} {A : PairMatrix F r n} {B δ : ℝ}

def fees (seed : Rect.Seed F q k) (hq : 2 ≤ q) (hi : Buffer (New s) (Old s) F)
    (lo : Buffer (↥Z) (New s) F) (ps : List (Hit s Z)) : ℕ :=
  Buffer.commitFees seed hq (unused s) (Dense.pairs s) (fun x : New s => x.val) (key s) hi ps +
  Buffer.commitFees seed hq (roots Z) (unused s) (fun x : ↥Z => x.val)
    (fun x : New s => x.val) lo (ps.map Prod.snd)

private theorem onePanel {R J T : Type} [DecidableEq R] [DecidableEq J] {u v : ℕ}
    (seed : Rect.Seed F q k) (hq : 2 ≤ q)
    (xs : List R) (ys : List J) (kx : R → Fin u) (ky : J → Fin v)
    (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    (hkx : Function.Injective kx) (hky : Function.Injective ky)
    (M : J → R → F) (ps : List (Path J (Path R T)))
    (rate : Rate seed hq B δ) (pos : 0 < B) (hr : 0 < r) (ht : 2*ps.length ≤ r)
    (ha : 2*ps.length ≤ xs.length) (hc : 2*ps.length ≤ ys.length)
    (perim : u+v+xs.length+ys.length+1 ≤ 8*n) (vol : xs.length*ys.length ≤ n*r) :
    (Buffer.commitFees seed hq xs ys kx ky (Buffer.start M) ps : ℝ) ≤
      50000 * longCost n r B δ := by
  have p := Buffer.indexed_sequence_le seed hq xs ys kx ky hx hy hkx hky M ps
  have rect := Buffer.work_le rate pos xs ys ht ha hc (Buffer.journal_start xs ys M ps)
  have root : √(1+(ps.length:ℝ)) ≤ 2 * √(r:ℝ) * Cost.logFactor r := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Cost.logFactor_ge_one hr))
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    exact_mod_cast (show 1 + ps.length ≤ 2^2*r by omega)
  have scale : (↑(u+v+xs.length+ys.length+1):ℝ) * ps.length ≤ 8*(n:ℝ)*r := by
    exact_mod_cast (Nat.mul_le_mul perim (show ps.length ≤ r by omega))
  have area : (↑(xs.length*ys.length):ℝ) ≤ (n:ℝ)*r := by exact_mod_cast vol
  have total : (Buffer.commitFees seed hq xs ys kx ky (Buffer.start M) ps : ℝ) ≤
      50000 * perPanel n r B δ * √(1+(ps.length:ℝ)) := by
    refine p.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left rect (by norm_num))).trans ?_)
    unfold perPanel
    have a := mul_le_mul_of_nonneg_right scale (Real.sqrt_nonneg (1+(ps.length:ℝ)))
    have b := mul_le_mul_of_nonneg_right area (Real.sqrt_nonneg (1+(ps.length:ℝ)))
    have c := mul_le_mul_of_nonneg_left b
      (by positivity : (0:ℝ) ≤ B*(4*(r:ℝ))^δ)
    linarith only [a,b,c,show 0 ≤ (n:ℝ)*r*√(1+(ps.length:ℝ)) by positivity,
      show 0 ≤ B*(4*(r:ℝ))^δ*((n:ℝ)*r*√(1+(ps.length:ℝ))) by positivity]
  unfold longCost
  rw [← mul_assoc]
  exact total.trans (mul_le_mul_of_nonneg_left root (by unfold perPanel; positivity))

theorem fees_le (seed : Rect.Seed F q k) (hq : 2 ≤ q) (m : Bank s Z F) (ps : List (Hit s Z))
    (rate : Rate seed hq B δ) (pos : 0 < B) (ad : Admissible A) (h : Completed A s Z)
    (h₀ : 2*ps.length ≤ Z.card) (h₁ : 2*ps.length ≤ n - s.card) (h₂ : 2*ps.length ≤ 2*s.card) :
    (fees seed hq (Buffer.start m.1) (Buffer.start m.2.1) ps : ℝ) ≤ 100000 * longCost n r B δ := by
  have dim : r ≤ 2*n := by simpa [ad.2,Nat.mul_comm] using Matrix.rank_le_card_width A
  have fresh : ∀ x, x ∈ unused s := by intro; simp [unused]
  have singles : ∀ x, x ∈ roots Z := by intro; simp [roots]
  have a : (unused s).length = n - s.card := by
    simp [unused,card_sdiff_of_subset (subset_univ s)]
  have b : (roots Z).length = Z.card := by simp [roots]
  obtain ⟨_,old,c⟩ := pairs_spec s
  have hr := ad.1
  have eq := h.2
  have hi := onePanel (n := n) seed hq (unused s) (Dense.pairs s)
    (fun x : New s => x.val) (key s) fresh old Subtype.val_injective (key_inj s) m.1 ps
    rate pos hr (by omega) (by omega) (by omega) (by omega)
    (Nat.mul_le_mul (by omega) (by omega))
  have ml : (ps.map Prod.snd).length = ps.length := by simp
  have lo := onePanel (n := n) seed hq (roots Z) (unused s)
    (fun x : ↥Z => x.val) (fun x : New s => x.val) singles fresh
    Subtype.val_injective Subtype.val_injective m.2.1 (ps.map Prod.snd)
    rate pos hr (by omega) (by omega) (by omega) (by omega)
    (by rw [Nat.mul_comm]; exact Nat.mul_le_mul (by omega) (by omega))
  rw [fees,Nat.cast_add]
  linarith only [hi,lo]

end UMP.Dictionary.Three.Batch.Indexed
