import UMP.Layers
import UMP.RankTest
import UMP.Candidates

/-!
# A Search implementation over every field with decidable equality

For distance 2a+1, generate exactly a deletions and a+1 insertions from
the live labels. Both streams exclude all previously changed labels.
Testing the proposed result uses only numerical pivots. The binomial
bound below explains the remaining dependence on the distance.
-/

namespace UMP.Layers
open Candidates Dictionary Batch
open scoped symmDiff

variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}

def seek (A : PairMatrix F r n) : Search n :=
  fun s t d =>
    if d = 2*(d/2)+1 then (restricted (s ∆ t) t (d/2)).find? (rankTest A)
    else none

theorem seek_exact (A : PairMatrix F r n) : Exact A (seek A) := by
  intro s t d
  unfold seek
  by_cases hd : d = 2*(d/2)+1
  · rw [ite_eq_left hd]
    cases e : (restricted (s ∆ t) t (d/2)).find? (rankTest A) with
    | none =>
      intro u hu
      obtain ⟨len,disj,hi,hc⟩ := hu
      exact List.find?_eq_none.mp e u (mem_restricted.mpr ⟨hc,len.trans hd,disj⟩)
        (rankTest_iff.mpr hi)
    | some u =>
      obtain ⟨hc,len,disj⟩ := mem_restricted.mp (List.mem_of_find?_eq_some e)
      exact ⟨len.trans hd.symm,disj,rankTest_iff.mp (List.find?_some e),hc⟩
  · rw [ite_eq_right hd]
    intro u hu
    have h := hu.2.2.length
    have := hu.1
    omega

/-- The number of numerical independence tests, including a successful one. -/
def tests (A : PairMatrix F r n) : List (Selection n) → ℕ
  | [] => 0
  | t :: ts => if rankTest A t then 1 else tests A ts + 1

theorem tests_le (A : PairMatrix F r n) (xs : List (Selection n)) :
    tests A xs ≤ xs.length ∧ (xs.find? (rankTest A) = none → tests A xs = xs.length) := by
  induction xs with
  | nil => exact ⟨le_rfl,fun _ => rfl⟩
  | cons t ts ih =>
    rw [tests,List.length_cons,List.find?_cons]
    cases e : rankTest A t with
    | true => simp
    | false => exact ⟨Nat.succ_le_succ ih.1, fun h => congrArg Nat.succ (ih.2 h)⟩

theorem scheduled_tests (A : PairMatrix F r n) (s t : Selection n) (a : ℕ) :
    let u := s ∆ t
    let lim := (t \ u).card.choose a * (tᶜ \ u).card.choose (a+1)
    let paid := tests A (restricted u t a)
    paid ≤ lim ∧ (seek A s t (2*a+1) = none → paid = lim) := by
  dsimp only
  rw [← length_restricted]
  have h := tests_le A (restricted (s ∆ t) t a)
  rw [seek, show (2*a+1)/2 = a by omega, ite_eq_left rfl]
  exact h

/-- A self-contained exact algorithm with a numerical independence test.
This version can also start at zero without the specialized passes. -/
def basic (A : PairMatrix F r n) :=
  walk r (seek A) (r/2) 0 ∅

theorem basic_route (A : PairMatrix F r n) :
    Route A ∅ (basic A).1 (basic A).2 :=
  route (seek_exact A) (a := 0) (f := r/2)
    ⟨independent_empty A,fun _ g => by rw [g.length]; omega⟩ (by omega)

theorem basic_optimal (A : PairMatrix F r n) : Optimal A (basic A).2 :=
  (basic_route A).optimal

/-- A certified partial solution after at most f layers. -/
theorem approximate (A : PairMatrix F r n) (f : ℕ) :
    let s := (walk r (seek A) f 0 ∅).2
    Independent A s ∧ ∀ t, Independent A t → f*t.card + (s ∩ t).card ≤ (f+1)*s.card := by
  have h := (walk_spec (seek_exact A)
    (show Ready A 0 ∅ from ⟨independent_empty A,fun _ g => by rw [g.length]; omega⟩) f).ready
  rw [zero_add] at h
  exact ⟨h.1,fun _ ht => h.approx ht⟩

end UMP.Layers
