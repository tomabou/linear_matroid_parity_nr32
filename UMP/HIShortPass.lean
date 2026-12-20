import UMP.HIContactTail

/-! # Short layers charge a representative scan only after a contact -/

namespace UMP.HI.Adaptive
open Layers Candidates Dictionary Reverse
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r n a k : ℕ} {s : UMP.Selection n}
  {A : PairMatrix F r n}

def consume (A : PairMatrix F r n) (a : ℕ) (s : UMP.Selection n) :
    Option (UMP.Selection n) → UMP.Reserve.Round n
  | none => UMP.Reserve.cached A (a-1) (labels s) s
  | some t =>
    let p := UMP.Reserve.cached A (a-1) (labels (s ∩ t)) t
    ⟨(t :: p.answer.1,p.answer.2),p.calls⟩

theorem consume_eq (A : PairMatrix F r n) (a : ℕ) (s : UMP.Selection n) (v) :
    (consume A a s v).answer = UMP.Reserve.consume A a s v := by cases v <;> rfl

theorem consume_tests [Fintype F] (ha : 1 ≤ a) (hs : Independent A s) (v) :
    (consume A a s v).calls ≤ allowance (Fintype.card F) r a := by
  have b : s.card ≤ r/2 := by have := hs.bound; omega
  cases v with
  | none =>
    rw [consume,UMP.Reserve.cached_eq]
    exact (UMP.Reserve.once_tests A ha s).trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ b))
  | some t =>
    cases a with
    | zero => omega
    | succ a =>
      simp only [consume,UMP.Reserve.cached_eq,Nat.add_sub_cancel]
      have h := UMP.Reserve.scan_tests A a (labels (s ∩ t)) t
      rw [length_labels] at h
      exact h.trans (Nat.mul_le_mul_right _
        (Nat.choose_le_choose _ ((Finset.card_le_card Finset.inter_subset_left).trans b)))

def shortPass (A : PairMatrix F r n) (a : ℕ) (s : UMP.Selection n) :=
  let z := execute A s (2*n+r) (a+1)
  match z.1 with
  | .done _ => (stop s).prepend [] z.2 0 0
  | .hit t k x y =>
    let v := s ∆ UMP.Reserve.names (t.path x ++ t.path y)
    let check := if k = a then validate s t v else (false,0)
    let q := consume A a s (if check.1 then some v else none)
    (stop q.answer.2).prepend q.answer.1 z.2 1 q.calls check.2

def Trace.out (p : Trace n) := (p.path,p.answer)

theorem shortPass_eq (a : ℕ) (hs : Independent A s) :
    let z := shortPass A a s
    (z.out,z.pairs) = fastStep A a s := by
  simp only [shortPass,fastStep]
  cases e : (execute A s (2*n+r) (a+1)).1 with
  | done => rfl
  | hit t j x y =>
    have eq := hit_check hs (Nat.le_add_right _ _) e
    by_cases h : j = a
    · subst j
      simp [Trace.out,Trace.prepend,stop,consume_eq,Option.filter,eq,validate_eq hs (Nat.le_add_right _ _) e]
    · simp [Trace.out,Trace.prepend,stop,consume_eq,h]

structure ShortSpec (A : PairMatrix F r n) (s : UMP.Selection n) (a f : ℕ) (p : Trace n) : Prop where
  segment : Segment A s (a+f) p.out
  measured : Measured r p
  count : p.runs ≤ f
  clean : p.contacts = 0 → p.tests = 0
  bound : ∀ [_inst : Fintype F], p.tests ≤ window (Fintype.card F) r f a

theorem pass_spec (ha : 1 ≤ a) (hs : Ready A a s) :
    ShortSpec A s a 1 (shortPass A a s) := by
  have h := fastStep_input ha hs
  rw [← shortPass_eq a hs.1] at h
  refine ⟨h.1,?_,?_,?_,?_⟩
  · have cost := (metered_input hs.1 (Nat.le_add_right (2*n) r) (a+1)).2.1
    simp only [shortPass]
    cases e : (execute A s (2*n+r) (a+1)).1 with
    | done => exact (measured_stop _).add _ _ cost (by decide)
    | hit t j x y =>
      refine (measured_stop _).add _ _ cost le_rfl _ ?_
      rw [one_mul]
      split
      · exact validate_work hs.1 (Nat.le_add_right _ _) e
      · exact Nat.zero_le _
  · simp only [shortPass]
    cases (execute A s (2*n+r) (a+1)).1 <;> exact le_rfl
  · simp only [shortPass]
    cases (execute A s (2*n+r) (a+1)).1 <;> simp [Trace.prepend,stop]
  · intro inst
    simp only [shortPass,window,Nat.add_zero]
    cases (execute A s (2*n+r) (a+1)).1 with
    | done => exact Nat.zero_le _
    | hit =>
      simp only [Trace.prepend,stop,Nat.add_zero]
      exact consume_tests ha hs.1 _

end UMP.HI.Adaptive
