import UMP.HIDirect

/-! # An optimal solver with at most 6 N r floor(sqrt r) HI pair tests -/

namespace UMP.HI.Adaptive
open Layers Candidates Dictionary Reverse
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r n b : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n}
open Layered (cutoff)

/-- When there are short layers to scan, first spend the spare searches
on direct improvements. With no short layers the tail already does this. -/
def extra (r : ℕ) := if cutoff r = 2 then 0 else 2*r.sqrt - runLimit r

def run (A : PairMatrix F r n) : Trace n :=
  let start := Stored.fast A
  let p := direct A (extra r) start.2
  {p with path := start.1 ++ p.path}

def solve (A : PairMatrix F r n) := (run A).answer

theorem initial (A : PairMatrix F r n) :
    Ready A 2 (Stored.fast A).2 ∧
      (∀ {l u}, Route A (Stored.fast A).2 l u → Route A ∅ ((Stored.fast A).1 ++ l) u) := by
  rw [Stored.fast_eq]
  obtain ⟨h1,h2,h3⟩ := Three.numerical_spec_field A
  exact ⟨⟨h1,h2⟩,h3⟩

theorem verified (A : PairMatrix F r n) :
    let p := run A
    Route A ∅ p.path p.answer ∧ Optimal A p.answer ∧
    p.path.length = p.answer.card ∧ p.runs ≤ runLimit r + extra r ∧
    p.contacts ≤ p.runs ∧ p.pairs ≤ p.runs * (3*(2*n)*r) ∧
    (p.contacts = 0 ∧ p.recovery = none → p.tests = 0) ∧
    (∀ [_inst : Fintype F], p.tests ≤ window (Fintype.card F) r (cutoff r-2) 2 +
      recoveryCost (Fintype.card F) r p.recovery) := by
  have h := (direct_spec (extra r) (initial A).1).1
  have route : Route A ∅ (run A).path (run A).answer := (initial A).2 h.route
  exact ⟨route,route.optimal,by simpa using route.length.symm,h.count,
    h.measured.2.1,h.measured.1,h.clean,h.bound⟩

/-- Scalar work on residual contact matrices. Support peeling and chart
updates have separate costs. -/
theorem gaussian_bound (A : PairMatrix F r n) :
    (run A).gaussian ≤ (run A).contacts * gaussianLimit r n :=
  (direct_spec (extra r) (initial A).1).1.measured.2.2

theorem optimal (A : PairMatrix F r n) : Optimal A (solve A) := (verified A).2.1

theorem pair_bound (A : PairMatrix F r n) (hr : 0 < r) :
    (run A).pairs ≤ 6*(2*n)*r*r.sqrt := by
  obtain ⟨_,_,_,count,_,pairs,_⟩ := verified A
  have pos : 1 ≤ r.sqrt := by
    have := Nat.lt_succ_sqrt r
    by_contra! h
    rw [show r.sqrt = 0 by omega] at this
    omega
  have lim : runLimit r + extra r ≤ 2*r.sqrt := by
    unfold extra runLimit cutoff
    split <;> omega
  exact pairs.trans ((Nat.mul_le_mul_right _ (count.trans lim)).trans_eq (by ring))

/-- A positive representative count with a small initial deficit locates
a failed independence check on a full search from a visited selection. -/
theorem small_gap (A : PairMatrix F r n)
    (few : (run A).answer.card < (Stored.fast A).2.card + extra r)
    (tests : 0 < (run A).tests) :
    ∃ u ∈ (Stored.fast A).2 :: (run A).path, Rejected A u := by
  let p := direct A (extra r) (Stored.fast A).2
  have h : Spec A (Stored.fast A).2 (extra r) p ∧
      Outcome A (Stored.fast A).2 (extra r) p := direct_spec _ (initial A).1
  change p.answer.card < _ at few
  change 0 < p.tests at tests
  rcases h.2 with long|⟨u,mem,bad⟩|clean
  · have := h.1.route.length
    omega
  · refine ⟨u,?_,bad⟩
    rcases List.mem_cons.mp mem with eq|m
    · exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ m)
  · exact False.elim ((Nat.ne_of_gt tests) clean.1)

end UMP.HI.Adaptive
