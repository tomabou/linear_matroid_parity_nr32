import UMP.WallRecoverScatter
import UMP.WallRecoverMemo
import UMP.WallConcrete

/-! # One forward and one backward tape per wall

Use the physical test-free matrix throughout. The two lists of links
are built before the terminal loop. The upper graph reads two slices
of these lists, also when tracing back an edge. The out-of-range case
only makes the function agree on arbitrary arguments. It is never
taken at an admissible positive length of a logged hit. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Shell.Chain.Probe
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {xs : List (Records.Pair n r N F)} {i k : ℕ}

section
variable (s Z t j H ps xs)

theorem ordinary_row (u : Place xs) : ordinaryTable s Z t j H ps xs (test _) u = 0 := by
  rw [ordinaryTable,physical_row]
  split
  · rfl
  simp [sparseNumeric,terms]

theorem ordinary_col (u : Place xs) : ordinaryTable s Z t j H ps xs u (test _) = 0 := by
  rw [ordinaryTable_eq _ _ _ _ _ _ _ 0,expanded_skew,← ordinaryTable_eq,ordinary_row,neg_zero]

theorem reuse_forward (k p d : ℕ) :
    let M := ordinaryTable s Z t j H ps xs
    let g := recoveryGrade s Z t j H (2*t.tick H+1) xs
    let a := recoveryGrade s Z t j H k xs
    forward M g (indexed g) p d = forward M a (indexed a) p d := by
  apply same_forward _ (ordinary_row s Z t j H ps xs) (ordinary_col s Z t j H ps xs)
  rintro (u|u|(_|_)) ne
  · rfl
  · rfl
  · rfl
  · exact (ne rfl).elim

theorem reuse_backward {k : ℕ} (high : t.tick H < beginAt s Z t j H + k) (d : ℕ) :
    let M := ordinaryTable s Z t j H ps xs
    let g := recoveryGrade s Z t j H (2*t.tick H+1) xs
    let a := recoveryGrade s Z t j H k xs
    backward M g (indexed g) (t.tick H) d = backward M a (indexed a) (t.tick H) d := by
  apply same_backward _ _ _ (ordinary_row s Z t j H ps xs)
  · rintro (u|u|(_|_)) ne
    · rfl
    · rfl
    · rfl
    · exact (ne rfl).elim
  · rw [Probe.test,recoveryGrade]
    omega
  · rw [Probe.test,recoveryGrade]
    omega

end

section
variable (s Z t j H prev ps)

def prepareUsing (M : Matrix (PointAt s Z t j H prev) (PointAt s Z t j H prev) F) :=
  let xs := table s Z t j H prev
  let h := t.tick H
  let p := beginAt s Z t j H
  let g := recoveryGrade s Z t j H (2*h+1) xs
  let l := limit s Z t j H
  let buckets := Scatter.index g p h l
  let positions := Scatter.ids buckets p h l
  let left := (forward M g positions p l).history
  let right := (backward M g positions h l).history
  (left,fun i =>
    let f := p+(i+1)
    let b := 2*h+1-f
    if b-p ≤ l ∧ h-b ≤ l then
      (left.drop (l-(b-p)), right.drop (l-(h-b)))
    else
      ((forward M g (indexed g) p (b-p)).history, (backward M g (indexed g) h (h-b)).history))

def preparePaths := prepareUsing s Z t j H prev
  (ordinaryTable s Z t j H ps (table s Z t j H prev))

theorem prepare_left :
    (preparePaths s Z t j H prev ps).1 = (layerTape s Z t j H ps prev).history := by
  dsimp only [preparePaths,prepareUsing,layerTape]
  rw [Scatter.forward_eq le_rfl,reuse_forward s Z t j H ps _ 0,ordinaryTable_eq _ _ _ _ _ _ _ 0]

theorem prepare_high (high : t.tick H < beginAt s Z t j H + (i+1)) :
    let xs := table s Z t j H prev
    let M := expandedTest s Z t j H ps xs (i+1) 0
    let h := t.tick H
    let p := beginAt s Z t j H
    let b := 2*h+1-(p+(i+1))
    let a := recoveryGrade s Z t j H (i+1) xs
    (preparePaths s Z t j H prev ps).2 i =
      ((forward M a (indexed a) p (b-p)).history,(backward M a (indexed a) h (h-b)).history) := by
  dsimp only [preparePaths,prepareUsing]
  split
  case isTrue cond =>
    rw [Scatter.forward_eq le_rfl,Scatter.backward_eq le_rfl,history_drop cond.1,
      backward_drop cond.2,reuse_forward s Z t j H ps _ (i+1),
      reuse_backward s Z t j H ps _ high,ordinaryTable_eq _ _ _ _ _ _ _ (i+1)]
  all_goals rw [reuse_forward s Z t j H ps _ (i+1),reuse_backward s Z t j H ps _ high,
    ordinaryTable_eq _ _ _ _ _ _ _ (i+1)]

def readHigh (M : Matrix (PointAt s Z t j H prev) (PointAt s Z t j H prev) F) (paths : ℕ →
    List (Links (Fin (table s Z t j H prev).length)) ×
    List (Joins (Fin (table s Z t j H prev).length))) :=
  let ys := table s Z t j H prev
  fun i =>
    let p := beginAt s Z t j H
    let f := p+(i+1)
    let b := 2*t.tick H+1-f
    let a := recoveryGrade s Z t j H (i+1) ys
    let pair := paths i
    let rows := ((pair.1.headD []).map Prod.fst).filter fun u => decide (a u = b ∧ u ≠ test _)
    let edges := ((pair.2.headD []).map Prod.fst).filter fun e => decide (a e.1 = f ∧ a e.2 = f)
    Visible.high s Z t j H prev (highEnds s Z t j H prev i) rows edges (projectPos s Z t j H prev i)
      (fun u x => M u (repPos s Z t j H prev i x))
      (fun u v w => (backtrack pair.1 u ++ traceRear pair.2 (v,w)).map ys.get)

theorem readHigh_eq (high : t.tick H < beginAt s Z t j H + (i+1)) :
    readHigh s Z t j H prev (ordinaryTable s Z t j H ps (table s Z t j H prev))
      (preparePaths s Z t j H prev ps).2 i = highPacket s Z t j H prev ps i := by
  dsimp only [readHigh]
  rw [prepare_high s Z t j H prev ps high,ordinaryTable_eq _ _ _ _ _ _ _ (i+1)]
  simp only [highPacket,frontRows,backEdges,linksAt,← backward_now]
  rfl

end

theorem tape_range {A : PairMatrix F r n} {x y : Node n r N}
    {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (high : t.tick H < beginAt s Z t j H + k) (cap : k ≤ limit s Z t j H) :
    let p := beginAt s Z t j H
    let b := 2*t.tick H+1-(p+k)
    b-p ≤ limit s Z t j H ∧ t.tick H-b ≤ limit s Z t j H := by
  have ph := (recovery_layout h good bound hit cut valid (xs := []) (by simp) cap).ph
  dsimp
  omega

def shared (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Frozen.Pivot (Node n r N))) : Packet.Make n r N F :=
  fun H prev f =>
    let ys := table s Z t j H prev
    let l := limit s Z t j H
    let M := memoTable s Z t j H ps ys
    let tapes := prepareUsing s Z t j H prev M
    let upper := readHigh s Z t j H prev M tapes.2
    let idx := Stream.Bands.prepare f l
    fun k =>
      let i := k-1
      if beginAt s Z t j H + (i+1) ≤ t.tick H then
        let ends := (idx.get i).positions
        Visible.star s Z t j H prev ends (selectRoute prev ys (tapes.1.drop (l-(i+1))) ends)
      else upper i

theorem shared_eq : shared s Z t j ps = make s Z t j ps := by
  funext H prev f k
  dsimp only [shared,make]
  rw [memoTable_eq,← preparePaths]
  split
  · rw [prepare_left]
    rfl
  · exact readHigh_eq s Z t j H prev ps (not_le.mp ‹_›)

end UMP.HI.PhaseLink.Reduced.Static.Join

namespace UMP.HI.Face.Stair.Logged.Compact
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real Virtual

variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ}

def sharedGraph (F : Type) [Field F] [DecidableEq F] (n r : ℕ) : Graphs F n r :=
  fun s Z j t ps => Static.Join.shared s Z t j ps

theorem sharedGraph_eq : sharedGraph F n r = fullGraph F n r := by
  funext s Z j t ps
  exact Static.Join.shared_eq

theorem sharedGraph_models (A : PairMatrix F r n) : ModelsAtHits A (sharedGraph F n r) :=
  by rw [sharedGraph_eq]; exact fullGraph_models A

end UMP.HI.Face.Stair.Logged.Compact
