import UMP.UnitCellPhase
import UMP.UnitLaterStep

/-! # Per-search space, including the reverse sweep on a short hit -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

open Dictionary Augment Cover Layers HI.Config
variable {q d m a k : ℕ} (R : Rect.Seed F q d) (hq : 2 ≤ q)
    {b : Buffers F} {T : Stored.Packed F s Z}

/-- This capacity covers the forward and reverse *numerical* edits
in one round. In particular it contains no term for multiplication,
for wall traversal, or for the number of rounds. -/
def slots (n r m : ℕ) :=
  2250000*(m+1)*(n*r) + 600000*(n*r)

structure Room (n r m : ℕ) (b : Buffers F) : Prop where
  size : Sized n r b
  space : slots n r m ≤ b.2.size

omit [Field F] [DecidableEq F] in
theorem Room.mono {u : ℕ} (h : Room n r m b) (le : u ≤ n) : Room u r m b := by
  refine ⟨h.size.mono le,le_trans ?_ h.space⟩
  unfold slots
  gcongr

theorem Room.search (w : Room n r m b) (ad : Admissible A)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (cap : FitsSize n r m) (le : k ≤ r) :
    (launch T k).2 ≤ b.2.size :=
  (launch_spec ad h good cap le).2.trans
    ((Nat.le_add_right _ (600000*(n*r))).trans w.space)

theorem Room.hit (w : Room n r m b) (ad : Admissible A)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (cap : FitsSize n r m) (rd : Ready A a s) (lo : 2 ≤ a) (hi : a < longLayer r)
    (v : Mem n r (2*n+r) F) (j : ℕ) (x y : Site n r (2*n+r))
    (found : (launch T (a+1)).1 = .hit v j x y) :
    (launch T (a+1)).2 + (freeze (width n r (2*n+r)) v).2 ≤ b.2.size := by
  have big := Nat.le_add_right (2*n) r
  have le : a+1 ≤ r := by have := Nat.sqrt_le_self (r-1); unfold longLayer at hi; omega
  obtain ⟨state,log,lanes,cost⟩ := signal ad h good cap le
  rw [found] at state log lanes
  generalize hit : (scheduleLog T (2*n+r) (a+1)).1 = o at state lanes
  cases state with
  | @hit _ t ds _ _ _ contact =>
    obtain ⟨eq,_⟩ := scheduleLog_open h good rd big hit
    subst j
    have fee := (freeze_spec ad h good rfl lo hi hit contact log lanes).2.2
    exact (Nat.add_le_add cost fee).trans w.space

theorem Room.blocking (w : Room n r m b) (ad : Admissible A)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (cap : FitsSize n r m) (rd : Ready A a s) (lo : 2 ≤ a) (hi : a < longLayer r) :
    let z := ProbeCell.blocking A R hq b T a
    let y := UnitLater.turn R hq T a
    z.1 = y.1 ∧ z.2 ≤ y.2 :=
  blocking_aux A R hq w.size T a
    (w.search A ad h good cap (by have := Nat.sqrt_le_self (r-1); unfold longLayer at hi; omega))
    (w.hit A ad h good cap rd lo hi)

theorem Room.terminal (w : Room n r m b) (ad : Admissible A)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (cap : FitsSize n r m) :
    let z := ProbeCell.terminal A R hq b T
    let y := UnitIteration.single R hq T
    z.1 = y.1 ∧ z.2.1 = y.2.1 ∧ z.2.2 ≤ y.2.2 :=
  terminal_aux A R hq w.size T (w.search A ad h good cap (Nat.div_le_self r 2))

end UMP.UnitCost.ProbeCell
