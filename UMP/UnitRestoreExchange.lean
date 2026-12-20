import UMP.UnitRestorePanels
import UMP.CostSetsPackExchange

/-! # Fully indexed restoration of a packed dictionary

The same two inverse address maps serve the pivot scans, the capture
of numerical factors, every tensor materialization, and the final pivot
map. The list and mask routines are those of `Stored.packedExchange`.
Only the proof evaluates the reference counters.
-/
namespace UMP.UnitRestore
open Dictionary Dictionary.Three Panels.Exec Panels.Exec.Buffering CostSets Finset
variable {F : Type} [Field F] [DecidableEq F] {r n q k : ℕ}
    {s t : Selection n} {Z W : Finset (Fin r)}
    (R : Rect.Seed F q k) (hq : 2 ≤ q)

def indexed (xs : List (Index s Z)) (ys : List (Fin n × Bool)) (b : ℕ)
    (fresh : List (Fin n × Bool)) (f : ℕ) (rs : List (Index s Z))
    (M : Data s Z F) : Stored.Repack.Table s Z F × ℕ :=
  let a := makeIndex rowKey xs
  let c := makeIndex colKey ys
  let z := panels R hq xs ys a.1 c.1 b fresh f rs M
  let g := 6+3*(xs.length+ys.length)+a.2+c.2+z.2
  match z.1 with
  | none => (none,g)
  | some (N,src) =>
    let t := gather xs a.1 src
    (some (N,t.1),g+t.2)

theorem indexed_spec (xs : List (Index s Z)) (ys : List (Fin n × Bool)) (b : ℕ)
    (fresh : List (Fin n × Bool)) (f : ℕ) (rs : List (Index s Z))
    (M : Data s Z F) (hx : 0 < xs.length) (ht : xs.length ≤ ys.length)
    (hr : rs.length ≤ xs.length) :
    let z := indexed R hq xs ys b fresh f rs M
    let t := indexedPanels R hq xs ys b fresh f rs M
    z.1 = t.1.1 ∧ z.2 ≤ 10+3*(xs.length+ys.length)+t.2+
      f*(320*(xs.length*ys.length))+96*t.1.2.1+3*t.1.2.2 := by
  let a := makeIndex rowKey xs
  let c := makeIndex colKey ys
  obtain ⟨e,h⟩ := panels_spec R hq xs ys a.1 c.1 b fresh f rs M hx ht hr
  dsimp only [indexed,indexedPanels]
  unfold a c at e h
  rw [e]
  cases (directPanels R hq xs ys (makeIndex rowKey xs).1 (makeIndex colKey ys).1 b fresh f rs M).1 with
  | none => exact ⟨rfl,by dsimp only; omega⟩
  | some pair =>
    rcases pair with ⟨N,src⟩
    exact ⟨rfl,by dsimp only; omega⟩

def exchange (t : Selection n) (W : Finset (Fin r)) (T : Stored.Packed F s Z) :
    Stored.Packed F t W × ℕ :=
  let b := Stored.widthLoop r
  let rs := scanRows s t Z W
  let xs := scanRows s ∅ Z ∅
  let ys := scanCols (∅ : Selection n) univ
  let cs := scanCols s t
  let f := Stored.rounds b.1 rs.1
  let z := indexed R hq xs.1 ys.1 b.1 cs.1 f.1 rs.1 (Stored.unpack T)
  let done := Stored.Repack.run t W xs.1 z.1
  (done.1,rs.2.length + xs.2.length + ys.2.length + cs.2.length +
    b.2.length + f.2.length + z.2 + done.2)

def batches (s t : Selection n) (Z W : Finset (Fin r)) :=
  ((rows s t Z W).length+r.sqrt)/(r.sqrt+1)

variable {A : PairMatrix F r n}

theorem exchange_spec (ad : Admissible A) (h : Augment.Completed A s Z)
    (t : Selection n) (W : Finset (Fin r)) (T : Stored.Packed F s Z) :
    let z := exchange R hq t W T
    let p := Stored.packedExchange R hq t W T
    z.1 = p.1.1 ∧
      z.2 ≤ p.2+96*p.1.2.1+3*p.1.2.2+(1+batches s t Z W)*(320*((2*n)*r)) := by
  have hr := ad.1
  have ht : r ≤ 2*n := by
    have g := Matrix.rank_le_card_width A
    rw [ad.2] at g
    simpa [Nat.mul_comm] using g
  have len : (rows s t Z W).length ≤ r := by
    apply le_trans (rows_nodup s t Z W).length_le_card
    simpa [Index,Nat.mul_comm] using h.2.le
  have ex := Stored.all_rows_length h
  have ey := Stored.all_cols_length n
  obtain ⟨eq,le⟩ := indexed_spec R hq (rows s ∅ Z ∅) (cols (∅ : Selection n) univ)
    (r.sqrt+1) (cols s t) (batches s t Z W) (rows s t Z W) (Stored.unpack T)
    (by rw [ex]; exact hr) (by rw [ex,ey]; exact ht) (by rw [ex]; exact len)
  rw [ex,ey,mul_comm r (2*n)] at le
  have q : ((rows s t Z W).length+(r.sqrt+1)-1)/(r.sqrt+1) = batches s t Z W := by
    unfold batches
    congr 1
  have aux : 10+3*(r+2*n) ≤ 320*((2*n)*r) := by
    have hn : 0 < 2*n := hr.trans_le ht
    have := Nat.le_mul_of_pos_right (2*n) hr
    omega
  simp only [exchange,Stored.packedExchange,(scanRows_spec _ _ _ _).1,(scanCols_spec _ _).1,
    (Stored.widthLoop_spec _).1,(Stored.rounds_spec _ _).1,q,eq]
  constructor
  · trivial
  · rw [add_mul 1 (batches s t Z W),one_mul]
    omega

end UMP.UnitRestore
