import UMP.RootScan
import Mathlib.Tactic.FieldSimp

/-!
# Pivot order for the actual three-cursor scan

The order lists active input choices. A surviving choice must have a
different input color from both pivots. Its Schur update uses only pivot
rows no later than itself. No completeness assumption on colors is needed.
-/

namespace UMP.Root

variable {K R G : Type*} [Field K] [DecidableEq R]

/-- Rows indexed strictly before a hit fail the predicate. -/
theorem miss_before {P : R → Prop} [DecidablePred P] {xs : List R} {i e : R}
    (hit : xs.find? (fun a => decide (P a)) = some e)
    (lt : xs.idxOf i < xs.idxOf e) : ¬ P i := by
  obtain ⟨he,l,r,rfl,miss⟩ := List.find?_eq_some_iff_append.mp hit
  have ne : e ∉ l := fun h => by simpa [he] using miss e h
  rw [List.idxOf_append_of_notMem ne] at lt
  have hi : i ∈ l := by
    by_contra hn
    rw [List.idxOf_append_of_notMem hn] at lt
    simp at lt
  simpa using miss i hi

/-- Cramer's rule will turn the vanishing minors into zero weights. -/
structure OrderedPivot (xs : List R) (c d : R → K) (color : R → G) (e f : R) : Prop where
  cross : Cross c d e f
  diff : color e ≠ color f
  early : ∀ i, color i ≠ color e → color i ≠ color f →
    (xs.idxOf i < xs.idxOf e → ¬Cross c d i f) ∧
    (xs.idxOf i < xs.idxOf f → ¬Cross c d e i)

variable {xs : List R} {c d : R → K} {color : R → G} {e f : R}

theorem scan_order [DecidableEq G] [DecidableEq K]
    (out : scan xs c d color = some (e,f)) :
    OrderedPivot xs c d color e f := by
  unfold scan at out
  split at out
  · contradiction
  rename_i a ha
  have first (i : R) (lt : xs.idxOf i < xs.idxOf a) : ¬Incident c d i :=
    miss_before (P := Incident c d) ha lt
  split at out
  · contradiction
  rename_i b hb
  have good : Incident c d b ∧ color b ≠ color a := by
    simpa only [decide_eq_true_eq] using List.find?_some hb
  have second (i : R) (lt : xs.idxOf i < xs.idxOf b) (ne : color i ≠ color a) :
      ¬Incident c d i := fun hi =>
    miss_before (P := fun j => Incident c d j ∧ color j ≠ color a) hb lt ⟨hi,ne⟩
  split at out
  · rename_i hab
    cases out
    refine ⟨hab,good.2.symm,?_⟩
    intro i ni _
    exact ⟨fun lt h => first i lt h.left, fun lt h => second i lt ni h.flip.left⟩
  rename_i hab
  split at out
  · contradiction
  rename_i g hg
  have hag : Cross c d a g := by simpa only [decide_eq_true_eq] using List.find?_some hg
  have third (i : R) (lt : xs.idxOf i < xs.idxOf g) : ¬Cross c d a i :=
    miss_before (P := Cross c d a) hg lt
  split at out
  · rename_i ne
    cases out
    refine ⟨hag,ne,?_⟩
    intro i _ _
    exact ⟨fun lt h => first i lt h.left,third i⟩
  rename_i h
  have eq : color a = color g := not_not.mp h
  have ia : Incident c d a := hag.left
  have cross : Cross c d b g := not_not.mp (fun h' => tied_rows good.1 hab h' hag)
  cases out
  refine ⟨cross,fun h' => good.2 (h'.trans eq.symm),?_⟩
  intro i _ ni
  exact ⟨fun lt h' => second i lt (fun h'' => ni (h''.trans eq)) h'.left,
    fun lt => tied_rows ia (fun h' => hab h'.flip) (third i lt)⟩

/-- The two pivot coefficients, for any additional column. -/
def minor2 (c d : R → K) (i j : R) := c i * d j - c j * d i

def eliminate2 (c d : R → K) (e f : R) (z : R → K) (i : R) :=
  z i - (minor2 c d i f / minor2 c d e f) * z e -
    (minor2 c d e i / minor2 c d e f) * z f

theorem OrderedPivot.nonzero (h : OrderedPivot xs c d color e f) :
    minor2 c d e f ≠ 0 := sub_ne_zero.mpr h.cross

/-- Elimination clears the pivot columns. -/
theorem OrderedPivot.clears (h : OrderedPivot xs c d color e f) (i : R) :
    eliminate2 c d e f c i = 0 ∧ eliminate2 c d e f d i = 0 := by
  have ne := h.nonzero
  constructor <;> unfold eliminate2 <;> field_simp <;> unfold minor2 <;> ring

/-- Both implications hold for any coordinate representation in the
pivot basis, independently of the algorithm used for the numerical solve. -/
theorem OrderedPivot.weights (h : OrderedPivot xs c d color e f)
    {i : R} (he : color i ≠ color e) (hf : color i ≠ color f)
    {u v : K} (hc : c i = u * c e + v * c f) (hd : d i = u * d e + v * d f) :
    (xs.idxOf i < xs.idxOf e → u = 0) ∧ (xs.idxOf i < xs.idxOf f → v = 0) := by
  obtain ⟨left,right⟩ := h.early i he hf
  constructor
  · intro lt
    apply mul_right_cancel₀ h.nonzero
    rw [zero_mul, minor2]
    calc
      _ = c i * d f - c f * d i := by rw [hc,hd]; ring
      _ = 0 := sub_eq_zero.mpr (not_not.mp (left lt))
  · intro lt
    apply mul_right_cancel₀ h.nonzero
    rw [zero_mul, minor2]
    calc
      _ = c e * d i - c i * d e := by rw [hc,hd]; ring
      _ = 0 := sub_eq_zero.mpr (not_not.mp (right lt))

/-- A zero prefix on the active order survives a pivot and the removal
of both pivot classes. The new active list may be any further restriction. -/
theorem OrderedPivot.zero_prefix (h : OrderedPivot xs c d color e f)
    {z : R → K} {cut : ℕ} (zero : ∀ j, xs.idxOf j < cut → z j = 0)
    {i : R} (he : color i ≠ color e) (hf : color i ≠ color f)
    (hi : xs.idxOf i < cut) : eliminate2 c d e f z i = 0 := by
  obtain ⟨left,right⟩ := h.early i he hf
  have ez : (minor2 c d i f / minor2 c d e f) * z e = 0 := by
    by_cases lt : xs.idxOf e < cut
    · rw [zero e lt,mul_zero]
    have t : minor2 c d i f = 0 := sub_eq_zero.mpr (not_not.mp (left (by omega)))
    rw [t,zero_div,zero_mul]
  have fz : (minor2 c d e i / minor2 c d e f) * z f = 0 := by
    by_cases lt : xs.idxOf f < cut
    · rw [zero f lt,mul_zero]
    have t : minor2 c d e i = 0 := sub_eq_zero.mpr (not_not.mp (right (by omega)))
    rw [t,zero_div,zero_mul]
  rw [eliminate2,zero i hi,ez,fz,sub_zero,sub_zero]

end UMP.Root
