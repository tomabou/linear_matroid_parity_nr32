import UMP.CoverSeparateCount
import UMP.CoverSeparate

/-!
# Counted dictionary test for guarded support components

Each pair uses at most two scans of the rows to detect dependence and
at most one scan to join components. A probe checks incidence, a two by
two minor against a fixed row, or membership of the union of supports.
The count concerns row probes on a given dictionary. It excludes basis
construction, materialization of the table, and set membership overhead.
-/

namespace UMP.Cover.Separate
open Dictionary Blocks

variable {F : Type} [Field F] [DecidableEq F]

section Probe
open Root

variable {X : Type} (xs : List X) (u v : X → F)

def probe : Bool × ℕ :=
  let q := seek (fun x => decide (Incident u v x)) xs
  match q.1 with
  | none => (true,q.2)
  | some a =>
    let z := seek (fun y => decide (Cross u v a y)) xs
    (z.1.isNone,q.2 + z.2)

theorem probe_le : (probe xs u v).2 ≤ 2 * xs.length := by
  rw [two_mul]
  have h := seek_le (fun x => decide (Incident u v x)) xs
  unfold probe
  dsimp only
  split
  · exact h.trans (Nat.le_add_right _ _)
  · exact Nat.add_le_add h (seek_le _ _)

theorem probe_iff (hx : ∀ x, x ∈ xs) :
    (probe xs u v).1 = true ↔ ∀ x y, ¬ Cross u v x y := by
  unfold probe
  dsimp only
  rw [seek_eq]
  cases he : xs.find? (fun x => decide (Incident u v x)) with
  | none =>
    exact iff_of_true rfl fun x _ hc =>
      List.find?_eq_none.mp he x (hx x) (decide_eq_true hc.left)
  | some a =>
    have ha : Incident u v a := by simpa only [decide_eq_true_eq] using List.find?_some he
    simp only [seek_eq,Option.isNone_iff_eq_none,List.find?_eq_none,decide_eq_true_eq]
    constructor
    · intro hn x y
      apply tied_rows ha
      · exact fun h => hn x (hx x) h.flip
      · exact hn y (hx y)
    · exact fun hn y _ => hn a y

theorem probe_eq [DecidableEq X] (hx : ∀ x, x ∈ xs) :
    (probe xs u v).1 = (scan xs u v id).isNone := by
  have hs := scan_spec xs hx u v id
  cases e : scan xs u v id with
  | none =>
    rw [e] at hs
    apply (probe_iff xs u v hx).mpr
    intro x y h
    exact hs ⟨x,y,h,fun he => h (by rw [show x = y from he])⟩
  | some p =>
    rw [e] at hs
    exact Bool.eq_false_iff.mpr fun he => (probe_iff xs u v hx).mp he _ _ hs.1

end Probe

variable {r n : ℕ} {A : PairMatrix F r n}
    {s : Selection n} {Z : Finset (Fin r)}
    (M : Matrix (Index s Z) (Fin n × Bool) F) (R : Blocks.Rows s Z)

def inspect (j : Fin n) :=
  probe (Blocks.order s Z) (masked M R j false) (masked M R j true)

theorem inspect_eq (j : Fin n) : (inspect M R j).1 = hit M R j :=
  probe_eq _ _ _ Blocks.order_full

def run (P : List (List (Index s Z))) :
    List (Fin n) → List (List (Index s Z)) × ℕ
  | [] => (P,0)
  | j :: js =>
    let t := inspect M R j
    let d := if t.1 then (P,0) else countedMerge (support M R j) P
    let q := run d.1 js
    (q.1,t.2 + d.2 + q.2)

theorem run_eq (P : List (List (Index s Z))) (js : List (Fin n)) :
    (run M R P js).1 = group (support M R) P (js.filter fun j => !(hit M R j)) := by
  induction js generalizing P with
  | nil => rfl
  | cons j js ih =>
    cases he : hit M R j <;> simp [run,inspect_eq,he,ih,countedMerge_eq,group]

theorem run_le (P : List (List (Index s Z))) (js : List (Fin n)) :
    (run M R P js).2 ≤ js.length * (2 * (Blocks.order s Z).length + P.flatten.length) := by
  induction js generalizing P with
  | nil => simp [run]
  | cons j js ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    have hi : (inspect M R j).2 ≤ 2 * (Blocks.order s Z).length := probe_le _ _ _
    let d := if (inspect M R j).1 then (P,0) else countedMerge (support M R j) P
    have hd : d.2 ≤ P.flatten.length ∧ d.1.flatten.length = P.flatten.length := by
      unfold d
      split
      · exact ⟨Nat.zero_le _,rfl⟩
      · rw [countedMerge_eq]
        exact ⟨countedMerge_le _ _,(merge_perm _ _).length_eq⟩
    have ht := ih d.1
    rw [hd.2] at ht
    exact Nat.add_le_add (Nat.add_le_add hi hd.1) ht

def tested : Bool × ℕ :=
  let q := run M R ((Blocks.order s Z).map fun x => [x]) (List.finRange n)
  (decide (R.card + capacity q.1 ≤ s.card),q.2)

theorem tested_eq : (tested M R).1 = test M R := by
  apply Bool.eq_iff_iff.mpr
  simp only [tested,decide_eq_true_eq,run_eq,test,generate,components,remaining]
  exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩

theorem tested_le (hr : 2 * s.card + Z.card = r) :
    (tested M R).2 ≤ 3 * n * r := by
  have h := run_le M R ((Blocks.order s Z).map fun x => [x]) (List.finRange n)
  have hlen : (Blocks.order s Z).length = r := by simp [Blocks.order,← hr,two_mul,add_assoc]
  rw [flatten_singletons,List.length_finRange,hlen] at h
  exact h.trans_eq (by ring)

theorem counted_optimal (h : Augment.Completed A s Z) (R : Blocks.Rows s Z) :
    ((tested (fundamental h) R).1 → Optimal A s) ∧
      (tested (fundamental h) R).2 ≤ 3 * n * r := by
  rw [tested_eq]
  exact ⟨optimal h R,tested_le _ R h.2⟩

end UMP.Cover.Separate
