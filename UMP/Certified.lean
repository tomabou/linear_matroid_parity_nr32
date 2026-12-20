import UMP.CoverOracle
import UMP.CoverSeparateComplete
import UMP.CoverSeparateCost
import UMP.GuardedWide

/-!
# Certified exits and exact fallback

The tests use the same packed dictionary that is needed by the next
numerical phase. The first comparison is a cheap special case. A failed
decision excludes both tight linear covers and disjoint row partitions
with no guard rows for this dictionary. It need not imply a gain.
-/

namespace UMP.Certified
open Augment Dictionary Cover Finset

variable {F : Type} [Field F] [DecidableEq F] {q r n : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n}

inductive Branch
  | first
  | partition
  | directions
  | resume
  deriving Repr, DecidableEq

def branch (e : F ≃ Fin q) (M : Lines.Data F s Z) : Branch :=
  if check M (Binary.zeros n) then .first
  else if Separate.test M ∅ then .partition
  else if (Lines.find e M).isSome then .directions
  else .resume

def Splits (M : Lines.Data F s Z) :=
  ∃ m : ℕ, ∃ B : Fin m → Blocks.Rows s Z,
      (∀ i k, i ≠ k → Disjoint (B i) (B k)) ∧ Blocks.check M ∅ B univ

theorem branch_spec (e : F ≃ Fin q) (h : Completed A s Z) :
    (branch e (fundamental h) ≠ .resume ↔
      Lines.Tight A s ∨ Splits (fundamental h)) ∧
    (branch e (fundamental h) ≠ .resume → Optimal A s) := by
  have h1 := Separate.test_iff_disjoint (fundamental h) ∅
  have h2 := Lines.found_iff e h
  change (Separate.test (fundamental h) ∅ = true ↔ Splits (fundamental h)) at h1
  unfold branch
  by_cases hz : check (fundamental h) (Binary.zeros n) = true
  · rw [ite_eq_left hz]
    have hg := (check_iff h _).mp hz
    have hguard : Lines.Tight A s := by
      refine ⟨guard A s (Binary.zeros n),?_,hg⟩
      exact (guard_rank h.independent _).le
    exact ⟨iff_of_true (by decide) (Or.inl hguard),fun _ => check_optimal h _ hz⟩
  rw [ite_eq_right hz]
  by_cases hp : Separate.test (fundamental h) ∅ = true
  · rw [ite_eq_left hp]
    exact ⟨iff_of_true (by decide) (Or.inr (h1.mp hp)),fun _ => Separate.optimal h ∅ hp⟩
  rw [ite_eq_right hp]
  by_cases hl : (Lines.find e (fundamental h)).isSome = true
  · rw [ite_eq_left hl]
    exact ⟨iff_of_true (by decide) (Or.inl (h2.mp hl)),fun _ => Lines.accepts e h hl⟩
  rw [ite_eq_right hl]
  simp [← h1,← h2,hp,hl]

def decideAt (e : F ≃ Fin q) (A : PairMatrix F r n) :=
  let x := Stored.firstPhase A
  branch e (Stored.unpack (Guarded.packAt A x.chosen x.active))

def run (e : F ≃ Fin q) (A : PairMatrix F r n) :=
  let x := Stored.firstPhase A
  let M := Guarded.packAt A x.chosen x.active
  if branch e (Stored.unpack M) = .resume then Guarded.resumeAt A x.path M
  else (x.path,x.chosen)

theorem decision (e : F ≃ Fin q) (A : PairMatrix F r n) :
    let x := Stored.firstPhase A
    let M := Stored.unpack (Guarded.packAt A x.chosen x.active)
    (decideAt e A ≠ .resume ↔ Lines.Tight A x.chosen ∨ Splits M) ∧
      (decideAt e A ≠ .resume → Optimal A x.chosen) := by
  obtain ⟨_,_,h,he⟩ := Guarded.initial_spec A
  dsimp only [decideAt]
  rw [he]
  exact branch_spec e h

theorem run_eq (e : F ≃ Fin q) (A : PairMatrix F r n) :
    run e A = Layered.run A := by
  dsimp only [run]
  split
  · rfl
  · next h => exact (Guarded.run_optimal ((decision e A).2 h)).symm

theorem route (e : F ≃ Fin q) (A : PairMatrix F r n) :
    Route A ∅ (run e A).1 (run e A).2 := by
  rw [run_eq]
  exact Layered.route _

def compressed (e : F ≃ Fin q) (A : PairMatrix F r n) :=
  let c := Dedup.compression e A
  let z := run e c.reduced
  (z.1.map c.lift,c.lift z.2)

theorem compressed_eq (e : F ≃ Fin q) (A : PairMatrix F r n) :
    compressed e A = Algorithm.run e A := by
  simp only [compressed,run_eq,Algorithm.run]

theorem optimal (e : F ≃ Fin q) (A : PairMatrix F r n) :
    Optimal A (compressed e A).2 := by
  rw [compressed_eq]
  exact Algorithm.optimal e A

theorem wide (e : F ≃ Fin q) (k : ℕ) (hk : 2 ≤ k) :
    let B := WideExample.input F k (by omega)
    2^(k-1) ≤ (WideExample.measuredLate B).2 ∧ decideAt e B = .first ∧
    (run e B).2.card = k ∧ Optimal B (run e B).2 := by
  intro B
  obtain ⟨_,_,hle,_,_,hopt,hc⟩ := WideExample.separation e k hk
  have hfirst := (WideExample.first_exit e k (Nat.lt_of_lt_of_le (by decide : 0 < 2) hk)).1
  refine ⟨hle,?_,?_⟩
  · dsimp only [decideAt,branch,B]
    rw [ite_eq_left hfirst]
  · rw [run_eq,← Guarded.run_eq e]
    exact ⟨hc,hopt⟩

end UMP.Certified
