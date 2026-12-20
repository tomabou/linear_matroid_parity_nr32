import UMP.HIWallExchange
import UMP.RootSweepPrepare
import UMP.RootSweepRestore

/-!
# Executable phase-end dictionary restoration

Each panel keeps the pivot map, prices the delayed reads, and materializes
its pending terms with the fixed tiled seed. Charges include failed panels.
-/
namespace UMP.Panels.Exec.Buffering
open Root.UnitStep.Stack
variable {I J F : Type} [Field F] [DecidableEq I] [DecidableEq J] [DecidableEq F]
    {q h : ℕ} (seed : Rect.Seed F q h) (hq : 2 ≤ q) (xs : List I) (ys : List J)
    (hx : ∀ i, i ∈ xs) (hy : ∀ j, j ∈ ys) {C δ : ℝ} {r n : ℕ}

def chunk (fresh : List J) (rs : List I) (M : Matrix I J F) :
    Option (Output I J F) × ℕ × ℕ :=
  let z := prepareFrom xs ys fresh M rs []
  match z.1 with
  | none => (none,z.2,0)
  | some (ts,src) =>
    let a := rectFlush seed hq xs ys M ts
    (some (a.1,src),z.2,a.2)

include hx hy in
theorem chunk_eq (fresh : List J) (rs : List I) (M : Matrix I J F) :
    (chunk seed hq xs ys fresh rs M).1 = panel fresh rs M := by
  simp only [chunk,from_zero xs ys hx hy,panel]
  cases prepare fresh rs M with
  | none => rfl
  | some z =>
    obtain ⟨ts,src⟩ := z
    simp [rectFlush_eq seed hq xs ys hx hy]

include hx hy in
theorem chunk_charge (rate : Rate seed hq C δ) (pos : 0 < C)
    (rows : xs.length = r) (cols : ys.length = n) (tall : r ≤ n)
    (fresh : List J) (rs : List I) (M : Matrix I J F)
    {b : ℕ} (le : rs.length ≤ b) (sq : b^2 ≤ 4*r) :
    let z := chunk seed hq xs ys fresh rs M
    z.2.1 ≤ b * ((fresh.length+1+xs.length+ys.length)*b) ∧
    (z.2.2 : ℝ) ≤ C * (4*(r:ℝ))^δ * (9*(n:ℝ)*r) := by
  have cost := (prepare_charge xs ys fresh M rs [] b (by simpa)).trans
    (Nat.mul_le_mul_right _ le)
  simp only [chunk,from_zero xs ys hx hy]
  cases eq : prepare fresh rs M with
  | none =>
    refine ⟨cost,?_⟩
    simp only [Nat.cast_zero]
    positivity
  | some z =>
    obtain ⟨ts,src⟩ := z
    refine ⟨cost,rectFlush_work seed hq xs ys rate pos M ts rows cols tall ?_⟩
    rw [width fresh rs M eq]
    exact (Nat.pow_le_pow_left le _).trans sq

def panels (b : ℕ) (fresh : List J) :
    ℕ → List I → Matrix I J F → Option (Output I J F) × ℕ × ℕ
  | 0,_,M => (some (M,fun _ => none),0,0)
  | k+1,rs,M =>
    let a := chunk seed hq xs ys fresh (rs.take b) M
    match a.1 with
    | none => (none,a.2)
    | some z =>
      let tail := panels b fresh k (rs.drop b) z.1
      (tail.1.map (fun y => (y.1,join z.2 y.2)),a.2.1+tail.2.1,a.2.2+tail.2.2)

include hx hy in
theorem panels_eq (b : ℕ) (fresh : List J) (k : ℕ) (rs : List I) (M : Matrix I J F) :
    (panels seed hq xs ys b fresh k rs M).1 = batches b fresh k rs M := by
  induction k generalizing rs M with
  | zero => rfl
  | succ k ih =>
    simp only [panels,batches,chunk_eq seed hq xs ys hx hy]
    cases panel fresh (rs.take b) M <;> simp [ih]

include hx hy in
theorem panels_charge (rate : Rate seed hq C δ) (pos : 0 < C)
    (rows : xs.length = r) (cols : ys.length = n) (tall : r ≤ n)
    (b : ℕ) (fresh : List J) (k : ℕ) (rs : List I) (M : Matrix I J F)
    (sq : b^2 ≤ 4*r) :
    let z := panels seed hq xs ys b fresh k rs M
    z.2.1 ≤ k * (b * ((fresh.length+1+xs.length+ys.length)*b)) ∧
    (z.2.2 : ℝ) ≤ (k:ℝ) * (C * (4*(r:ℝ))^δ * (9*(n:ℝ)*r)) := by
  induction k generalizing rs M with
  | zero => simp [panels]
  | succ k ih =>
    have co := chunk_charge seed hq xs ys hx hy rate pos rows cols tall fresh (rs.take b)
      M (List.length_take_le _ _) sq
    rw [panels]
    dsimp only
    rw [Nat.succ_mul,Nat.cast_succ,add_mul (k:ℝ),one_mul]
    cases (chunk seed hq xs ys fresh (rs.take b) M).1 with
    | none =>
      exact ⟨co.1.trans (Nat.le_add_left _ _),co.2.trans (le_add_of_nonneg_left (by positivity))⟩
    | some z =>
      have back := ih (rs.drop b) z.1
      dsimp only
      rw [Nat.cast_add,add_comm (k*_ : ℕ),add_comm ((k:ℝ)*_)]
      exact ⟨Nat.add_le_add co.1 back.1, add_le_add co.2 back.2⟩

end UMP.Panels.Exec.Buffering

namespace UMP.Stored
open Augment Dictionary Dictionary.Three Finset Panels.Exec Root.UnitStep.Stack
variable {F : Type} [Field F] [DecidableEq F] {r n q e : ℕ} {s t : Selection n}
    {Z W : Finset (Fin r)} {A : PairMatrix F r n}
    (seed : Rect.Seed F q e) (hq : 2 ≤ q)

def tiledExchange (t : Selection n) (W : Finset (Fin r)) (T : Packed F s Z) :
    Packed F t W × ℕ × ℕ :=
  let b := r.sqrt+1
  let rs := rows s t Z W
  let z := Buffering.panels seed hq (rows s ∅ Z ∅) (cols ∅ univ) b (cols s t)
    ((rs.length+b-1)/b) rs (unpack T)
  (orderPack s t Z W z.1,z.2)

theorem tiledExchange_eq (t : Selection n) (W : Finset (Fin r)) (T : Packed F s Z) :
    (tiledExchange seed hq t W T).1 = exchange t W T := by
  simp only [tiledExchange,Buffering.panels_eq seed hq _ _ mem_all_rows mem_all_cols]
  exact orderPack_batched (Nat.succ_pos r.sqrt) t W T

theorem tiledExchange_spec (h : Completed A s Z) (h' : Completed A t W) (hw : W ⊆ Z)
    {T : Packed F s Z} (good : unpack T = fundamental h) :
    (tiledExchange seed hq t W T).1 = pack (fundamental h') := by
  rw [tiledExchange_eq,← orderPack_batched (Nat.succ_pos r.sqrt)]
  exact orderPack_fundamental (Nat.succ_pos r.sqrt) h h' hw good

theorem tiledExchange_charge {C δ : ℝ} (rate : Rate seed hq C δ) (pos : 0 < C)
    (ad : Admissible A) (h : Completed A s Z) (t : Selection n) (W : Finset (Fin r))
    (T : Packed F s Z) :
    let z := tiledExchange seed hq t W T
    let k := ((rows s t Z W).length+r.sqrt)/(r.sqrt+1)
    z.2.1 ≤ k * (16*(2*n)*r) ∧
    (z.2.2 : ℝ) ≤ (k:ℝ) * (C * (4*(r:ℝ))^δ * (9*((2*n:ℕ):ℝ)*r)) := by
  have tall : r ≤ 2*n := by
    have u := Matrix.rank_le_card_width A
    rw [ad.2] at u
    simpa [Nat.mul_comm] using u
  have hr := ad.1
  have sq : (r.sqrt+1)^2 ≤ 4*r := by
    have t := Nat.sqrt_le r
    by_cases z : r.sqrt = 0
    · rw [z]; omega
    · nlinarith
  have cols_le : (cols s t).length ≤ 2*n := by
    have g : (t \ s).card ≤ n := (card_le_univ _).trans (by simp)
    simp [cols,List.length_product]
    omega
  let b := r.sqrt+1
  let rs := rows s t Z W
  have co := Buffering.panels_charge seed hq _ _ mem_all_rows mem_all_cols rate pos
    (all_rows_length h) (all_cols_length n) tall b (cols s t) ((rs.length+b-1)/b) rs
    (unpack T) sq
  have cap : b*((cols s t).length+1+r+2*n : ℕ)*b ≤ 16*(2*n)*r := by
    calc
      _ = ((cols s t).length+1+r+2*n)*b^2 := by ring
      _ ≤ (4*(2*n))*(4*r) := Nat.mul_le_mul (by omega) sq
      _ = _ := by ring
  rw [show rs.length+b-1 = rs.length+r.sqrt by unfold b; omega] at co
  refine ⟨co.1.trans (Nat.mul_le_mul_left _ ?_),co.2⟩
  rw [all_rows_length h,all_cols_length,← Nat.mul_assoc]
  exact cap

end UMP.Stored
