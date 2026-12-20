import UMP.CostLong
import UMP.UnitRestoreBound
import UMP.UnitThreePrice
import UMP.UnitFirstBank
import UMP.UnitTriApply

/-! # The shared panel algorithm immediately after the opening sweep

Use the same implementation for every exchange, including the first
multi-pivot restoration. The initial and final dictionaries may coincide.
Even a zero-panel invocation pays for constructing indices and repacking.
-/
namespace UMP.HI.Carry
open Dictionary Dictionary.Three Root.UnitStep.Stack Augment Finset Real
variable {F : Type} [Field F] [DecidableEq F] {n r q k : ℕ}
    {s t : Selection n} {Z W : Finset (Fin r)}
    {A : PairMatrix F r n} {B δ : ℝ}
    (seed : Rect.Seed F q k) (hq : 2 ≤ q)

/-- The path list is a list of constant-size records. Count each gain
with a guard, increment and cursor advance. -/
private def tally {X : Type} : List X → ℕ × ℕ
  | [] => (0,1)
  | _::xs =>
    let z := tally xs
    (z.1+1,1+1+1+z.2)

private theorem tally_spec {X : Type} (xs : List X) : tally xs = (xs.length,3*xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [tally,ih]; omega

/-- Both panels are built once from the incoming dictionary. The buffered
sweep supplies exactly the records consumed by replay and the counter. -/
def prepareSweep (T : Stored.Packed F s Z) :
    ((Selection n × Finset (Fin r)) × ℕ × ℕ) × ℕ :=
  let b := Batch.Indexed.indexedBank T
  let z := Batch.Indexed.execute seed hq s Z b.1
  let w := Batch.Indexed.indexedApply s Z z.1.pivots
  let t := tally z.1.pivots
  ((w.1,t.1,z.1.visits), b.2+z.2+w.2+t.2)

theorem prepareSweep_eq (T : Stored.Packed F s Z) :
    let z := Batch.Dense.pass s Z (Batch.startBank (Stored.unpack T))
    (prepareSweep seed hq T).1 = (z.pivots.foldl Batch.applyHit (s,Z),z.pivots.length,z.visits) := by
  let m := Batch.startBank (Stored.unpack T)
  have eq := Batch.Indexed.pass_eq seed hq s Z m
  have ps : (Batch.Indexed.execute seed hq s Z m).1.pivots =
      (Batch.Dense.pass s Z m).pivots := congrArg Run.pivots eq
  have vs : (Batch.Indexed.execute seed hq s Z m).1.visits =
      (Batch.Dense.pass s Z m).visits := congrArg Run.visits eq
  unfold m at ps vs
  simp only [prepareSweep,Batch.Indexed.indexedBank_eq,ps,vs,(Batch.Indexed.indexedApply_spec _ _ _).1,
    tally_spec]

theorem prepareSweep_le (T : Stored.Packed F s Z)
    (rate : Rate seed hq B δ) (pos : 0 < B) (ad : Admissible A)
    (h : Completed A s Z) :
    ((prepareSweep seed hq T).2:ℝ) ≤ 100200 * longCost n r B δ := by
  let b := Batch.Indexed.indexedBank T
  let z := Batch.Indexed.execute seed hq s Z b.1
  let w := Batch.Indexed.indexedApply s Z z.1.pivots
  have init : b.2 ≤ 1000*(n*r) := Batch.Indexed.indexedBank_le T h ad
  have sweepCost : (z.2:ℝ) ≤ 100100 * longCost n r B δ :=
    Batch.Indexed.pass_le seed hq b.1 rate pos ad h
  have eq := Batch.Indexed.pass_eq seed hq s Z b.1
  have ps : z.1.pivots = (Batch.Dense.pass s Z b.1).pivots := congrArg Run.pivots eq
  have hits : z.1.pivots.length ≤ r := by
    rw [ps]
    have := (Batch.Indexed.lengths b.1).1
    have len : Z.card ≤ r := by simpa using card_le_univ Z
    omega
  have replay : w.2 ≤ 200*(n+r+z.1.pivots.length+1) := (Batch.Indexed.indexedApply_spec _ _ _).2
  have extra : ((↑(b.2 + w.2 + (tally z.1.pivots).2):ℝ)) ≤ 100 * longCost n r B δ := by
    apply Batch.Indexed.extra_le pos ad.1
    have dim : r ≤ 2*n := by simpa [ad.2,Nat.mul_comm] using Matrix.rank_le_card_width A
    have hr := ad.1
    have hn : 0 < n := by omega
    have := Nat.le_mul_of_pos_left r hn
    have := Nat.le_mul_of_pos_right n hr
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    rw [tally_spec]
    dsimp only
    omega
  change (↑(b.2+z.2+w.2+(tally z.1.pivots).2):ℝ) ≤ _
  push_cast at extra ⊢
  linarith only [sweepCost,extra]

def opening (T : Stored.Packed F s Z) : Batch.Output F r n × ℕ :=
  let z := prepareSweep seed hq T
  let w := z.1.1
  let p := UnitRestore.exchange seed hq w.1 w.2 T
  (⟨w.1,w.2,p.1,z.1.2.1,z.1.2.2⟩,z.2+p.2)

private theorem matchTable (T : Stored.Packed F s Z) (t : Selection n) (W : Finset (Fin r)) :
    (Stored.packedExchange seed hq t W T).1.1 =
    Batch.Dense.packed s t Z W (Stored.unpack T) := by
  rw [Stored.packedExchange_eq,Stored.tiledExchange_eq,Batch.Dense.packed_eq,
    Batch.Dense.restore_eq,Stored.restore_eq,← Stored.exchange_eq]
  simp only [Stored.exchange,Stored.unpack_pack]

theorem opening_eq (T : Stored.Packed F s Z) :
    (opening seed hq T).1 = Batch.Dense.finish (Stored.unpack T) := by
  dsimp only [opening]
  rw [prepareSweep_eq]
  simp only [Batch.Dense.finish,UnitRestore.exchange_eq,matchTable]

theorem opening_le (T : Stored.Packed F s Z)
    (rate : Rate seed hq B δ) (pos : 0 < B) (ad : Admissible A)
    (h : Completed A s Z)
    (g : Completed A (Batch.Dense.finish (Stored.unpack T)).chosen
      (Batch.Dense.finish (Stored.unpack T)).active) :
    ((opening seed hq T).2:ℝ) ≤ 100212 * longCost n r B δ := by
  dsimp only [opening]
  rw [prepareSweep_eq]
  rw [Nat.cast_add,show (100212:ℝ) = 100200+12 by norm_num,add_mul]
  exact add_le_add (prepareSweep_le seed hq T rate pos ad h)
    (UnitRestore.exchange_long_le seed hq T rate pos ad h g)

end UMP.HI.Carry
