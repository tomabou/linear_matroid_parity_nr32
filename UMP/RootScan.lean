import UMP.RootDemand

/-!
# Certified choices and retry at a single root demand

The order enumerates the active options. Several options are allowed to
have equal numerical coefficients. A failed recursive comparison coarsens
the certified classes. Soundness of the refinement suffices. The reference
scan here may restart from the head; the cursor amortization is separate.
-/

namespace UMP.Root
open UMP.Profile

variable {K R S G : Type*} [Field K]

abbrev Incident (c d : R → K) (e : R) := c e ≠ 0 ∨ d e ≠ 0

abbrev Cross (c d : R → K) (e f : R) := c e * d f ≠ c f * d e

theorem Cross.left {c d : R → K} {e f : R} (h : Cross c d e f) :
    Incident c d e := by
  by_cases he : c e = 0
  · right
    intro he'
    exact h (by simp [he,he'])
  · exact Or.inl he

theorem Cross.flip {c d : R → K} {e f : R} (h : Cross c d e f) :
    Cross c d f e := Ne.symm h

/-- Transitivity of collinearity through a nonzero numerical row. -/
theorem tied_rows {c d : R → K} {e f g : R} (hf : Incident c d f)
    (h : ¬ Cross c d e f) (k : ¬ Cross c d f g) : ¬ Cross c d e g := by
  have h₁ : c e * d f = c f * d e := not_not.mp h
  have h₂ : c f * d g = c g * d f := not_not.mp k
  intro hn
  apply hn
  cases hf with
  | inl hf =>
    apply mul_right_cancel₀ hf
    calc
      _ = c e * (c f * d g) := by ac_rfl
      _ = c g * (c e * d f) := by rw [h₂]; ac_rfl
      _ = _ := by rw [h₁]; ac_rfl
  | inr hf =>
    apply mul_right_cancel₀ hf
    calc
      _ = (c e * d f) * d g := by ac_rfl
      _ = (c f * d g) * d e := by rw [h₁]; ac_rfl
      _ = _ := by rw [h₂]; ac_rfl

section Search

variable [DecidableEq G] [DecidableEq K]

/-- Actual deterministic three-cursor choice at the start of an attempt. -/
def scan (order : List R) (c d : R → K) (color : R → G) : Option (R × R) :=
  match order.find? (fun e => decide (Incident c d e)) with
  | none => none
  | some a =>
    match order.find? (fun e => decide (Incident c d e ∧ color e ≠ color a)) with
    | none => none
    | some b =>
      if Cross c d a b then some (a,b)
      else
        match order.find? (fun e => decide (Cross c d a e)) with
        | none => none
        | some g => if color a ≠ color g then some (a,g) else some (b,g)

def ScanSpec (c d : R → K) (color : R → G) (out : Option (R × R)) : Prop :=
  match out with
  | some (e,f) => Cross c d e f ∧ color e ≠ color f
  | none => ¬∃ e f, Cross c d e f ∧ color e ≠ color f

/-- Every successful candidate is numerically independent and crosses
certified colors. Failure rules out every candidate with these properties. -/
theorem scan_spec (order : List R) (covers : ∀ e, e ∈ order)
    (c d : R → K) (color : R → G) :
    ScanSpec c d color (scan order c d color) := by
  unfold scan
  split
  · rename_i ha
    rintro ⟨e,f,hef,_⟩
    exact List.find?_eq_none.mp ha e (covers e) (decide_eq_true hef.left)
  · rename_i a ha
    have hit : Incident c d a := by simpa only [decide_eq_true_eq] using List.find?_some ha
    split
    · rename_i hb
      have same (e : R) (he : Incident c d e) : color e = color a := by
        by_contra hn
        exact List.find?_eq_none.mp hb e (covers e) (decide_eq_true (And.intro he hn))
      rintro ⟨e,f,hef,ne⟩
      exact ne ((same e hef.left).trans (same f hef.flip.left).symm)
    · rename_i b hb
      have good : Incident c d b ∧ color b ≠ color a :=
        by simpa only [decide_eq_true_eq] using List.find?_some hb
      split
      · rename_i h
        exact ⟨h,good.2.symm⟩
      · rename_i hab
        split
        · rename_i hg
          have same (e : R) : ¬ Cross c d a e := by
            intro he
            exact List.find?_eq_none.mp hg e (covers e) (decide_eq_true he)
          rintro ⟨e,f,hef,_⟩
          exact tied_rows hit (fun h => same e h.flip) (same f) hef
        · rename_i g hg
          have hag : Cross c d a g := by simpa only [decide_eq_true_eq] using List.find?_some hg
          split
          · rename_i ne
            exact ⟨hag,ne⟩
          · rename_i h
            have eq : color a = color g := not_not.mp h
            exact ⟨not_not.mp (fun h' => tied_rows good.1 hab h' hag),
              fun h' => good.2 (h'.trans eq.symm)⟩

end Search

/-- A sound refinement need not distinguish all and only parallel rays. -/
def Sound (row : R → S → K) (color : R → G) : Prop :=
  ∀ e f, color e = color f → Parallel (row e) (row f)

def merge [DecidableEq G] (color : R → G) (e f i : R) : G :=
  if color i = color f then color e else color i

theorem merge_sound [DecidableEq G] (row : R → S → K) (color : R → G)
    (live : ∀ e, row e ≠ 0) (sound : Sound row color)
    {e f : R} (fail : Parallel (row e) (row f)) :
    Sound row (merge color e f) := by
  intro i j hij
  unfold merge at hij
  split at hij <;> split at hij
  · rename_i hi hj
    exact sound i j (hi.trans hj.symm)
  · rename_i hi _
    exact ((sound i f hi).trans_live fail.symm (live f)).trans_live (sound e j hij) (live e)
  · rename_i _ hj
    exact ((sound i e hij).trans_live fail (live e)).trans_live (sound f j hj.symm) (live f)
  · exact sound i j hij

variable [Fintype R]

def numClasses [DecidableEq G] (color : R → G) : ℕ :=
  (Finset.univ.image color).card

theorem merge_decreases [DecidableEq G] (color : R → G) (e f : R)
    (hne : color e ≠ color f) :
    numClasses (merge color e f) < numClasses color := by
  apply Finset.card_lt_card
  have sub : Finset.univ.image (merge color e f) ⊆ Finset.univ.image color := by
    intro g hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    apply Finset.mem_image.mpr
    unfold merge
    split
    · exact ⟨e,Finset.mem_univ _,rfl⟩
    · exact ⟨i,Finset.mem_univ _,rfl⟩
  refine (Finset.ssubset_iff_of_subset sub).mpr
    ⟨color f,Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩,?_⟩
  intro h
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
  unfold merge at he
  split at he
  · exact hne he
  · rename_i hn
    exact hn he

/-- Successful results carry the actual two earlier choices. -/
def RetrySpec (row : R → S → K) (c d : R → K) (out : Option (R × R)) : Prop :=
  match out with
  | some (e,f) => Cross c d e f ∧ Independent (row e) (row f)
  | none => ¬ Independent (ray row c) (ray row d)

section Retry
variable [DecidableEq K] [DecidableEq G]

/-- Retry after an unsuccessful earlier comparison. The finite fuel bound
is justified by the strict drop in the number of certified classes. -/
def retry (order : List R) (c d : R → K) (test : R → R → Bool) :
    ℕ → (R → G) → Option (R × R)
  | 0, _ => none
  | fuel + 1, color =>
    match scan order c d color with
    | none => none
    | some (e,f) => if test e f then some (e,f)
        else retry order c d test fuel (merge color e f)

theorem retry_spec (order : List R) (covers : ∀ e, e ∈ order)
    (row : R → S → K) (live : ∀ e, row e ≠ 0)
    (c d : R → K) (test : R → R → Bool)
    (test_ok : ∀ e f, test e f = true ↔ Independent (row e) (row f))
    (fuel : ℕ) (color : R → G) (sound : Sound row color)
    (enough : numClasses color < fuel) :
    RetrySpec row c d (retry order c d test fuel color) := by
  induction fuel generalizing color with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ fuel ih =>
    rw [retry]
    have hscan := scan_spec order covers c d color
    cases out : scan order c d color with
    | none =>
      rw [out] at hscan
      change ¬ Independent (ray row c) (ray row d)
      rw [equal_age]
      rintro ⟨e,f,cross,ind⟩
      exact hscan ⟨e,f,cross,fun he => (independent_iff _ _).mp ind (sound e f he)⟩
    | some p =>
      obtain ⟨e,f⟩ := p
      rw [out] at hscan
      change Cross c d e f ∧ color e ≠ color f at hscan
      by_cases yes : test e f = true
      · simp only [yes, ↓reduceIte]
        exact ⟨hscan.1,(test_ok e f).mp yes⟩
      · have neg : ¬ Independent (row e) (row f) := fun hi => yes ((test_ok e f).mpr hi)
        have fail : Parallel (row e) (row f) :=
          not_not.mp (fun hn => neg ((independent_iff _ _).mpr hn))
        simp only [yes]
        exact ih _ (merge_sound row color live sound fail)
          (lt_of_lt_of_le (merge_decreases color e f hscan.2) (Nat.le_of_lt_succ enough))

/-- Completeness and soundness of the actual deterministic choice algorithm.
The lower comparator may be implemented by recursion on strictly earlier ages. -/
theorem retry_success_iff (order : List R) (covers : ∀ e, e ∈ order)
    (row : R → S → K) (live : ∀ e, row e ≠ 0)
    (c d : R → K) (test : R → R → Bool)
    (test_ok : ∀ e f, test e f = true ↔ Independent (row e) (row f))
    (color : R → G) (sound : Sound row color) :
    (retry order c d test (numClasses color + 1) color).isSome = true ↔
    Independent (ray row c) (ray row d) := by
  have hr := retry_spec order covers row live c d test test_ok _ color sound
    (Nat.lt_succ_self _)
  cases out : retry order c d test (numClasses color + 1) color with
  | none =>
    rw [out] at hr
    change ¬Independent (ray row c) (ray row d) at hr
    simp [hr]
  | some p =>
    obtain ⟨e,f⟩ := p
    rw [out] at hr
    change Cross c d e f ∧ Independent (row e) (row f) at hr
    exact ⟨fun _ => (equal_age row c d).mpr ⟨e,f,hr⟩,fun _ => rfl⟩
end Retry

/-- A frozen target in a mixed-age call needs only one genuine contributor. -/
theorem frozen_one_iff (row : R → S → K) (c : R → K) (v : S → K)
    (fr : Frozen row c) (e : R) (he : c e ≠ 0) (live : row e ≠ 0) :
    Independent (ray row c) (earlier v) ↔ Independent (row e) v := by
  rw [unequal_age]
  constructor
  · rintro ⟨f,hf,hi⟩
    rw [independent_iff] at hi ⊢
    exact fun h => hi ((fr f e hf he).trans_live h live)
  · exact fun h => ⟨e,he,h⟩

end UMP.Root
