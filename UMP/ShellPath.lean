import UMP.ShellSplit
import Mathlib.Data.Finset.Card

/-!
# Counting actual consecutive-pair edits (§5.3)

The charge is the size of the symmetric difference of two sets of directed
adjacencies. It is not the number of entries in a table that might contain
adjacencies. No assumption that moved labels form an interval is made.
-/
namespace UMP.Shell
variable {α : Type*} [DecidableEq α]

/-- Number of deletions and insertions between finite records. -/
def edits (s t : Finset α) : ℕ := (s \ t).card + (t \ s).card

private theorem cut_triangle (s t u : Finset α) :
    (s \ u).card ≤ (s \ t).card + (t \ u).card := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro a
  simp only [Finset.mem_sdiff, Finset.mem_union]
  grind

theorem edits_triangle (s t u : Finset α) : edits s u ≤ edits s t + edits t u := by
  have h₁ := cut_triangle s t u
  have h₂ := cut_triangle u t s
  unfold edits
  omega

private theorem insert_diff (s t : Finset α) (a : α) :
    (insert a s \ insert a t).card ≤ (s \ t).card := by
  apply Finset.card_le_card
  intro i
  simp only [Finset.mem_sdiff, Finset.mem_insert]
  grind

theorem edits_insert_both (s t : Finset α) (a : α) :
    edits (insert a s) (insert a t) ≤ edits s t :=
  Nat.add_le_add (insert_diff s t a) (insert_diff t s a)

theorem edits_insert (s : Finset α) (a : α) : edits (insert a s) s ≤ 1 := by
  have hx : insert a s \ s ⊆ ({a} : Finset α) := by
    intro i
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hx' := Finset.card_le_card hx
  have hy : s \ insert a s = ∅ := by
    ext i
    simp; grind
  simp only [Finset.card_singleton] at hx'
  simpa [edits, hy] using hx'

theorem edits_comm (s t : Finset α) : edits s t = edits t s :=
  Nat.add_comm _ _

/-- A generator is recorded once for each adjacent ordered pair in a block. -/
def adj : List α → Finset (α × α)
  | [] => ∅
  | [_] => ∅
  | x :: y :: l => insert (x,y) (adj (y::l))

theorem adj_length (l : List α) : (adj l).card ≤ l.length := by
  induction l with
  | nil => simp [adj]
  | cons x l ih =>
    cases l with
    | nil => simp [adj]
    | cons y l =>
      rw [adj, List.length_cons]
      exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ih _)

private theorem erase_head (x : α) (l : List α) :
    edits (adj (x::l)) (adj l) ≤ 1 := by
  cases l with
  | nil => simp [adj, edits]
  | cons y l =>
    rw [adj]
    exact edits_insert _ _

/-- Removing one label deletes at most two adjacencies and creates at most one. -/
theorem erase_middle (s t : List α) (x : α) :
    edits (adj (s ++ x :: t)) (adj (s ++ t)) ≤ 3 := by
  induction s with
  | nil =>
    simpa only [List.nil_append] using Nat.le_trans (erase_head x t) (by decide : 1 ≤ 3)
  | cons y s ih =>
    cases s with
    | nil =>
      simp only [List.cons_append, List.nil_append]
      have h₁ := erase_head y (x::t)
      have h₂ := erase_head x t
      have h₃ := erase_head y t
      rw [edits_comm] at h₃
      have h₄ := edits_triangle (adj (y::x::t)) (adj (x::t)) (adj t)
      have h₅ := edits_triangle (adj (y::x::t)) (adj t) (adj (y::t))
      omega
    | cons z s =>
      simp only [List.cons_append] at *
      simp only [adj]
      exact le_trans (edits_insert_both _ _ _) ih

def kept (p : α → Bool) (l : List α) : List α := l.filter p
def moved (p : α → Bool) (l : List α) : List α := l.filter (fun i => !p i)

omit [DecidableEq α] in
theorem sizes (p : α → Bool) (l : List α) :
    (kept p l).length + (moved p l).length = l.length := by
  unfold kept moved
  induction l with
  | nil => rfl
  | cons x t ih =>
    cases h : p x <;> simp [h] <;> omega

theorem adj_filter (p : α → Bool) (l s : List α) :
    edits (adj (s ++ l)) (adj (s ++ kept p l)) ≤ 3 * (moved p l).length := by
  unfold kept moved
  induction l generalizing s with
  | nil => simp [edits]
  | cons x t ih =>
    cases h : p x with
    | false =>
      have h₁ := erase_middle s t x
      have h₂ := ih s
      have h₃ := edits_triangle (adj (s ++ x::t)) (adj (s ++ t)) (adj (s ++ t.filter p))
      simp [h]
      omega
    | true =>
      simpa [h] using ih (s ++ [x])

theorem adj_keep (p : α → Bool) (l : List α) :
    edits (adj l) (adj (kept p l)) ≤ 3 * (moved p l).length := by
  simpa only [List.nil_append] using adj_filter p l []

/-- Concrete algorithm on an ordered list. `retire` peels any set of
coordinates into terminal bins. `divide` retains the larger part in place
and installs a fresh path in the smaller part. -/
inductive Paths : List α → Split → ℕ → Prop where
  | stop (l : List α) : Paths l (.stop l.length) (adj l).card
  | retire {l : List α} {S : Split} {n : ℕ} (p : α → Bool) :
      Paths (kept p l) S n →
      Paths l (.cut S (moved p l).length) (edits (adj l) (adj (kept p l)) + n)
  | divide {l : List α} {S U : Split} {n m : ℕ} (p : α → Bool)
      (heavy : (moved p l).length ≤ (kept p l).length) :
      Paths (kept p l) S n → Paths (moved p l) U m →
      Paths l (.fork S U)
        (edits (adj l) (adj (kept p l)) + (adj (moved p l)).card + n + m)

namespace Paths

theorem weight {l : List α} {t : Split} {n : ℕ} (e : Paths l t n) :
    t.weight = l.length := by
  induction e with
  | stop => rfl
  | retire p _ ih => rw [Split.weight, ih]; exact sizes p _
  | divide p _ _ _ ih₁ ih₂ => rw [Split.weight, ih₁, ih₂]; exact sizes p _

theorem charge {l : List α} {t : Split} {n : ℕ} (e : Paths l t n) :
    n ≤ 4*t.moves + 3*l.length := by
  induction e with
  | stop l =>
    have h := adj_length l
    omega
  | @retire l S n p _ ih =>
    have h := adj_keep p l
    have h' := sizes p l
    rw [Split.moves]
    omega
  | @divide l S U n m p heavy left right ih₁ ih₂ =>
    have h := adj_keep p l
    have h' := sizes p l
    have h'' := adj_length (moved p l)
    have h₃ : U.weight ≤ S.weight := by rw [left.weight, right.weight]; exact heavy
    rw [Split.attach_cost _ _ h₃, right.weight]
    omega

/-- Includes first installation and all terminal releases. -/
theorem total {l : List α} {t : Split} {n B : ℕ} (e : Paths l t n)
    (h : t.bins ≤ B) :
    (adj l).card + n ≤ (4*B.log2+12)*l.length := by
  have h₁ := e.charge
  have h₂ := t.moves_log h
  rw [e.weight] at h₂
  have h₃ := adj_length l
  grind

end Paths
end UMP.Shell
