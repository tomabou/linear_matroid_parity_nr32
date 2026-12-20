import UMP.CostSetsPack
import UMP.CostLongPanels

/-! # One implementation of dictionary exchange

Mask scans, shared inverse positions, panel preparation, numerical
flushes and row packing are all evaluated on the same selected lists.
The outer cost counts the work around the two numerical counters.
-/

namespace UMP.Stored
open Augment Dictionary Dictionary.Three Finset Panels.Exec Root.UnitStep.Stack CostSets
variable {F : Type} [Field F] [DecidableEq F] {r n q e : ℕ} {s t : Selection n}
    {Z W : Finset (Fin r)} {A : PairMatrix F r n} (seed : Rect.Seed F q e) (hq : 2 ≤ q)

/-- Integer panel width, by an elementary scan of successive squares. -/
def widthLoop : ℕ → ℕ × Trace
  | 0 => (1,[.test])
  | i+1 =>
    let p := widthLoop i
    if p.1*p.1 ≤ i+1 then
      (p.1+1, [.test,.step,.step,.test,.step] ++ p.2)
    else
      (p.1, [.test,.step,.step,.test] ++ p.2)

theorem widthLoop_spec (r : ℕ) :
    (widthLoop r).1 = r.sqrt+1 ∧ (widthLoop r).2.length ≤ 5*r+1 := by
  induction r with
  | zero => simp [widthLoop]
  | succ r ih =>
    have up := Nat.sqrt_succ_le_succ_sqrt r
    have lo := Nat.sqrt_le_sqrt (Nat.le_succ r)
    change (r+1).sqrt ≤ r.sqrt+1 at up
    change r.sqrt ≤ (r+1).sqrt at lo
    simp only [widthLoop,ih.1,← Nat.le_sqrt]
    split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

def rounds {I : Type} (b : ℕ) (rs : List I) : ℕ × Trace :=
  ((rs.length+b-1)/b, [.step,.step,.step,.test] ++ (rs.map fun _ => [.step,.test,.read]).flatten)

theorem rounds_spec {I : Type} (b : ℕ) (rs : List I) :
    (rounds b rs).1 = (rs.length+b-1)/b ∧ (rounds b rs).2.length = 3*rs.length+4 := by
  simp [rounds]
  omega

def packedExchange (t : Selection n) (W : Finset (Fin r)) (T : Packed F s Z) :
    (Packed F t W × ℕ × ℕ) × ℕ :=
  let b := widthLoop r
  let rs := scanRows s t Z W
  let xs := scanRows s ∅ Z ∅
  let ys := scanCols (∅ : Selection n) univ
  let cs := scanCols s t
  let k := rounds b.1 rs.1
  let z := Buffering.indexedPanels seed hq xs.1 ys.1 b.1 cs.1 k.1 rs.1 (unpack T)
  let done := Repack.run t W xs.1 z.1.1
  ((done.1,z.1.2), rs.2.length + xs.2.length + ys.2.length + cs.2.length +
    b.2.length + k.2.length + z.2 + done.2)

theorem packedExchange_eq (t : Selection n) (W : Finset (Fin r)) (T : Packed F s Z) :
    (packedExchange seed hq t W T).1 = tiledExchange seed hq t W T := by
  simp only [packedExchange,tiledExchange,(scanRows_spec _ _ _ _).1,(scanCols_spec _ _).1,
    (widthLoop_spec _).1,(rounds_spec _ _).1,(Buffering.indexedPanels_spec _ _ _ _ _ _ _ _ _ mem_all_rows).1,
    Repack.run_eq]

theorem packedExchange_tight (ad : Admissible A) (h : Completed A s Z) (g : Completed A t W)
    (T : Packed F s Z) :
    (packedExchange seed hq t W T).2 ≤ 240*(2*n)*r := by
  have hr := ad.1
  have tall : r ≤ 2*n := by
    have u := Matrix.rank_le_card_width A
    rw [ad.2] at u
    simpa [Nat.mul_comm] using u
  have hn : 0 < n := by omega
  have ds : (rows s t Z W).length ≤ r := by
    rw [rows_length]
    have top : removed s ∅ Z ∅ = univ :=
      eq_univ_of_forall fun i => (mem_rows i).mp (mem_all_rows i)
    have full := all_rows_length h
    rw [rows_length,top] at full
    exact (card_le_card (subset_univ _)).trans_eq full
  have a := scanRows_spec s t Z W
  have b := scanRows_spec s ∅ Z ∅
  have c := scanCols_spec (∅ : Selection n) univ
  have d := scanCols_spec s t
  have w := widthLoop_spec r
  let xs := rows s ∅ Z ∅
  let ys := cols (∅ : Selection n) univ
  let rs := rows s t Z W
  let q := (rs.length + (r.sqrt+1) - 1)/(r.sqrt+1)
  have he : xs.length = r := all_rows_length h
  have hy : ys.length = 2*n := all_cols_length n
  have idx := (Buffering.indexedPanels_spec seed hq xs ys (r.sqrt+1) (cols s t) q rs (unpack T) mem_all_rows).2
  let p := Buffering.indexedPanels seed hq xs ys (r.sqrt+1) (cols s t) q rs (unpack T)
  have out := Repack.run_le t W xs p.1.1
  have dim : 2*t.card + W.card = r := by have := g.2; omega
  rw [dim,he] at out
  rw [he,hy] at idx
  simp only [packedExchange,a.1,b.1,c.1,d.1,w.1,(rounds_spec _ _).1,(rounds_spec _ _).2]
  have prod : r * (18*r+35*n+4) ≤ 75*n*r := by
    nlinarith
  have maxq : q ≤ 2*r := by
    have small : rs.length ≤ r := ds
    exact (Nat.div_le_self _ _).trans (by have := Nat.sqrt_le_self r; omega)
  have gather : r*(12+6*rs.length+3*q) ≤ 36*(n*r) := by
    have small : rs.length ≤ r := ds
    nlinarith
  have un := Nat.le_mul_of_pos_right n hr
  have ur := Nat.le_mul_of_pos_left r hn
  dsimp only [p,q,xs,ys,rs] at idx out gather
  rw [Nat.mul_assoc 75] at prod
  rw [Nat.mul_assoc 240,Nat.mul_assoc 2]
  omega

theorem packedExchange_le (ad : Admissible A) (h : Completed A s Z) (g : Completed A t W)
    (T : Packed F s Z) :
    (packedExchange seed hq t W T).2 ≤ 400*(2*n)*r := by
  exact (packedExchange_tight seed hq ad h g T).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 240 ≤ 400)))

end UMP.Stored
