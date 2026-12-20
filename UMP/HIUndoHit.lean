import UMP.CostHIFreeze
import UMP.HIUndoIndex
import UMP.HIUndoCoverage
import UMP.HIOnlineRun

/-! # A sparse reverse pass for the heads of the online computation

The measured work is bucket insertions, two passes over the head log,
lane and bucket visits (including the tip), and scalar assignments.
Owner lookup is separated out for replacement by a single pass.
-/
namespace UMP.HI.Reverse.Heads
open Dictionary Config Cover Augment Peel Frozen PhaseLink PhaseLink.Reduced Recorder Meter.Augmented
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r N k j : ℕ}
    {s : UMP.Selection n} {Z : Finset (Fin r)} {A : PairMatrix F r n}
    {T : Stored.Packed F s Z} {t : State (Node n r N) F} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}

def applyUndo (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (es : List (Step2 (Node n r N) × Node n r N))
    (idx : (Node n r N → List (Node n r N)) × ℕ) :=
  let c := setup s Z N
  let m := undoSweep (lanes c (es.map Prod.fst)) idx.1 (c.dropPivot t j) t.A es
  ({t with A := m.1},idx.2 + 2*es.length + m.2.1 + m.2.2)

def undoFreeze (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (es : List (Step2 (Node n r N) × Node n r N)) :=
  applyUndo s Z t j es (undoIndex s Z t j (toSteps es))

theorem online_heads (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (k : ℕ) :
    (Online.search T N k).1.state.1.2 = (run T N k).1.state.2 := by
  rw [← (Online.search_spec h good bound k).1,erasure,forget_state]

theorem undoFreeze_spec (ad : Admissible A)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : N = 2*n+r) (lo : 2 ≤ j) (hi : j < longLayer r)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y) :
    let m := undoFreeze s Z t j (Online.search T N k).1.state.1.2
    m.1 = Schur.freeze s Z t j (ds.map Step2.pivot) ∧ m.2 ≤ 216*(n*r) := by
  have hr := ad.1
  have dim : r ≤ 2*n := by simpa [ad.2,Nat.mul_comm] using Matrix.rank_le_card_width A
  have large : 2*n ≤ N := by omega
  have small : j ≤ r := by
    have := Nat.sqrt_le_self (r-1)
    unfold longLayer at hi
    omega
  have stop : (scheduleLog T N k).1.state = (t,ds) := by rw [hit]; rfl
  have a := scheduleLog_contacts h good large hit
  have pr : (run T N k).1.state.2.map Prod.fst = ds := by rw [project,stop]
  have ts : toSteps (run T N k).1.state.2 = ds.map Step2.pivot := by rw [toSteps,pr]
  have sides := scheduleLog_sides h good large stop
  obtain ⟨_,len,_,_,_⟩ := scheduleLog_terminal h good large stop
  have init := startLanes_length (N := N) h
  let c := setup s Z N
  let ax := lanes c ds
  let idx := undoIndex s Z t j (ds.map Step2.pivot)
  have row : ax.1.length ≤ 2*r := by
    have eq := lanes_length c ds true
    simp only [ite_true] at eq
    exact eq.trans_le ((Nat.add_le_add init.1 sides.1).trans_eq (by ring))
  have col : ax.2.length ≤ 4*n := by
    have eq := lanes_length c ds false
    simp only [Bool.false_eq_true,ite_false] at eq
    exact eq.trans_le ((Nat.add_le_add init.2 sides.2).trans_eq (by ring))
  have size : ∀ v, (idx.1 v).length ≤ r+2 :=
    fun v => (a.index_length v).trans (Nat.add_le_add_right small 2)
  obtain ⟨sc,wr⟩ := undoSweep_work ax idx.1 (c.dropPivot t j) t.A (run T N k).1.state.2
    row col size hr dim
  rw [ts] at sc
  have total := sc.trans (Nat.add_le_add (Nat.mul_le_mul_left _ sides.2)
    (Nat.mul_le_mul_left _ sides.1))
  rw [show 6*r*(2*n)+9*n*r = 21*(n*r) by ring] at total
  have le : (run T N k).1.state.2.length ≤ 2*n := by rw [← List.length_map (f := Prod.fst),pr]; exact len
  have use : idx.2 ≤ 128*(n*r) := a.index_work bound dim lo hi
  have eq := undo_matrix (index := idx.1) h good large hit (fun _ _ m => a.index_mem m)
  dsimp only [undoFreeze,applyUndo]
  rw [online_heads h good large,ts,pr]
  constructor
  · rw [eq,Schur.freeze_eq]
  · change idx.2 + 2*(run T N k).1.state.2.length +
      (undoSweep ax idx.1 (c.dropPivot t j) t.A (run T N k).1.state.2).2.1 +
      (undoSweep ax idx.1 (c.dropPivot t j) t.A (run T N k).1.state.2).2.2 ≤ _
    have := Nat.le_mul_of_pos_right n hr
    omega

end UMP.HI.Reverse.Heads
