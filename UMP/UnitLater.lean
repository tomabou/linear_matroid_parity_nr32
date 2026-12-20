import UMP.UnitRootHit
import UMP.UnitTail
import UMP.UnitSecondCast

/-!
# Metered recurrence from a length-three dictionary to a final selection

The implementation in UnitStepCode passes the encoded dictionary between
iterations. Here we analyze the recurrence directly on packed dictionaries. In a short round
a failed search just retains the current dictionary. The successful
case restores the dictionary directly from the two decoded masks.
The last part uses the one-path rule and a terminating search.
-/
namespace UMP.UnitLater
open UnitSearch UnitRoot HI HI.Config HI.Reverse HI.PhaseLink Dictionary Cover Augment Layers
open HI.Face.Stair.Logged Root.UnitStep.Stack
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r a f q d m : ℕ} {s : Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}
    {δ C : ℝ} (seed : Rect.Seed F q d) (hq : 2 ≤ q)

def turn (T : Stored.Packed F s Z) (a : ℕ) : UnitSecond.Input F r n × ℕ :=
  let z := launch T (a+1)
  match z.1 with
  | .done _ => (⟨s,Z,T⟩,z.2+100)
  | .hit m j _ _ =>
    let w := solveHit seed hq s Z m j
    let e := UnitRestore.exchange seed hq w.1.last w.1.active T
    (⟨w.1.last,w.1.active,e.1⟩,z.2+w.2+e.2+100)

/-- The only recursive state is the current dictionary, the remaining
short-round count, and the next layer number. -/
def loop : ℕ → ℕ → {s : Selection n} → {Z : Finset (Fin r)} →
    Stored.Packed F s Z → Selection n × ℕ
  | 0,_,_,_,T => UnitSearch.suffix seed hq (r/2+1) T
  | f+1,a,_,_,T =>
    let first := turn seed hq T a
    let rest := loop f (a+1) first.1.table
    (rest.1,first.2+rest.2)

/-- The size-dependent part of the charge for one search. It is paid
once per round, irrespective of the number of gains in that round. -/
noncomputable def widthFee (m n r : ℕ) : ℝ := 2250000*(m:ℝ)*n*r

noncomputable def ceilingFee (C δ : ℝ) (n r : ℕ) :=
  3200000000000*(n:ℝ)*r + rootPrice C δ n r

theorem ceiling_nonneg (pos : 0 < C) (δ : ℝ) (n r : ℕ) :
    0 ≤ ceilingFee C δ n r := by unfold ceilingFee rootPrice; positivity

omit [DecidableEq F] in
theorem turn_price (ad : Admissible A) {g p u e : ℕ}
    (sweep : p ≤ 2250000*(m+1)*(n*r))
    (read : (u:ℝ) ≤ 3100000000000*(n:ℝ)*r +
      rootPrice C δ n r * UnitBand.multiple g) :
    (↑(p+u+e+100) : ℝ) ≤
      ceilingFee C δ n r * UnitBand.multiple g + e + widthFee m n r := by
  have dim := UnitSearch.dim ad
  have nr : 1 ≤ (n:ℝ)*r := by
    exact_mod_cast Nat.mul_pos (show 0 < n by have := ad.1; omega) ad.1
  have paid := Nat.cast_le (α:=ℝ) |>.mpr sweep
  have le := mul_le_mul_of_nonneg_left (UnitBand.one_le g)
    (show 0 ≤ (n:ℝ)*r by positivity)
  unfold ceilingFee widthFee
  push_cast at paid ⊢
  linarith only [paid,read,le,nr]

end UMP.UnitLater
