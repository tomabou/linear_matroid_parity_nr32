import UMP.CostCursorSweep

/-!
# Physical band comparators

All recursive calls are constructed from the source test and the measured
step. There is no assumed comparator. The bound applies to the comparison
component of the same sweep whose pivots and terminal table are certified.
-/
namespace UMP.Root.UnitStep.Stack.Tower
open ScanCost Finset

variable (F : Type) [Field F] [DecidableEq F] {U : Type}
    (B : ℕ → Type) [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (order : ∀ j, List (B j))

def asks : (k : ℕ) → (build F B x y order k).M →
    Ask (B k) (build F B x y order k).S (build F B x y order k).T
  | 0 => fun m => ScanCost.source m
  | k+1 => fun m =>
    ScanCost.step (asks k m.2) (((build F B x y order k).d.snap m.2).active) (order k) m.1

theorem asks_spec (covers : ∀ j, ∀ u, u ∈ order j)
    (k : ℕ) (m : (build F B x y order k).M) :
    Correct (asks F B x y order k m) ((build F B x y order k).d.snap m) := by
  induction k with
  | zero => exact source_spec m
  | succ k ih => exact step_spec (ih m.2) (covers k) m.1

omit [∀ j, DecidableEq (B j)] in
theorem top_le (a : ℕ) :
    2 * Fintype.card (B (a+1)) ≤ bill B (a+1) := by
  unfold bill
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last]
  have h := Nat.le_mul_of_pos_right (2 * Fintype.card (B (a+1)))
    (Nat.succ_pos (5 * Fintype.card (B a)))
  exact h.trans (Nat.le_add_left _ _ |>.trans (Nat.le_add_left _ _))

end UMP.Root.UnitStep.Stack.Tower

namespace UMP.HI.Face.Stair.Layout
open Finset Root.UnitStep.Stack Root.UnitStep.Stack.ScanCost Shell.Chain

variable {I W F : Type} [Fintype I] [LinearOrder I] [Field F] [DecidableEq F]
    {n r a : ℕ} {L start tip : I → ℕ} {m : Menu I n} {g : Fin n → I}
    {x : I → Selection n → W → F} {B : Table I (W → F) F r}
    {A : PairMatrix F r n} {s : Selection n}

theorem private_central (L : I → ℕ) (m : Menu I n) (start tip : I → ℕ)
    (a : ℕ) (Z : Finset (Fin r)) :
    let qs := centralPairs L m start tip a Z
    Private qs ∧ qs.length ≤ Fintype.card (Band L m start tip a Z (a+1)) := by
  intro qs
  obtain ⟨nd,mem⟩ := centralPairs_spec L m start tip a Z
  have distinct : ∀ p ∈ qs, ∀ q ∈ qs, p ≠ q → p.1 ≠ q.2 ∧ p.2 ≠ q.2 := by
    intro p hp q hq h
    obtain ⟨i,rfl⟩ := (mem _).mp hp
    obtain ⟨j,rfl⟩ := (mem _).mp hq
    constructor
    · intro e
      exact Bool.false_ne_true (congrArg (fun z => z.2.val) e)
    · intro e
      exact h (congrArg (centerPair Z) (congrArg Prod.fst e))
  have pd : Private qs := List.Pairwise.imp_of_mem (fun hp hq => distinct _ hp _ hq) nd
  have nd' : (qs.map Prod.snd).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun h => h.2) pd)
  exact ⟨pd,by simpa using nd'.length_le_card⟩

def bandComparisons (start tip : I → ℕ) (a : ℕ) (Z : Finset (Fin r))
    (D : Matrix (Cell L m r) (Cell L m r) F) :=
  let b := bandStack F L m start tip a Z
  let ask := Tower.asks F (Band L m start tip a Z) low high (bandOrder L m start tip a Z) (a+1)
  walk b.d ask (centralPairs L m start tip a Z) (b.load D fun _ => true) (id,b.d.init)

theorem bandComparisons_spec (cap : ∀ i, start i + L i ≤ 2*a+1) (ha : Admissible A)
    (ind : Independent A s)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (grade : Complementary (2*a+1) (stage start (2*a+1)) B)
    (skew : ∀ u v, B u v = -B v u) (Z : Finset (Fin r)) :
    let D := table B x L m
    let z := bandComparisons start tip a Z D
    z.1 = bandSweep start tip a Z D ∧ z.2 ≤ 69336*(2*n)*r + 1 := by
  intro D z
  let b := bandStack F L m start tip a Z
  let R := Band L m start tip a Z
  let t := bandSweep start tip a Z D
  obtain ⟨pd,len⟩ := private_central L m start tip a Z
  obtain ⟨eq,le⟩ := walk_spec (d := b.d) (m := b.load D fun _ => true) (s := (id,b.d.init))
    (Tower.asks_spec F R low high (bandOrder L m start tip a Z)
      (fun j => (bandOrder_spec _ _ _ _ _ _ j).2) (a+1)) pd (fun _ _ _ => Iff.rfl)
  refine ⟨eq,le.trans ?_⟩
  change 180*t.visits + 68*(centralPairs L m start tip a Z).length + 1 ≤ _
  have vis : t.visits ≤ 324*(2*n)*r :=
    (bandSweep_spec cap ha ind P Q grade skew Z).2.2.2.2.2
  have num := (Nat.mul_le_mul_left 2 len).trans
    ((Tower.top_le R a).trans (admissible_bill cap ha ind P Q Z))
  rw [Nat.mul_assoc 324] at vis num
  rw [Nat.mul_assoc 69336]
  omega

end UMP.HI.Face.Stair.Layout
