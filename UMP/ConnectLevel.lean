import UMP.ConnectEdit

/-!
# Smaller-side selection after a forest cut

The size invariant at level i is 2^i times the number of vertices
in each tree at most N. Cutting a tree edge and choosing the smaller
side makes that side small enough for level i+1. The component set is
computed from the forest labels. Ties favor the first endpoint.
-/

namespace UMP.Connect
open Finset

variable {V : Type} {L U : List (Edge V)} {e : Edge V} {x y z : V}

theorem Forest.filter (h : Forest L) (p : Edge V → Bool) : Forest (L.filter p) := by
  induction h with
  | nil => exact .nil
  | join _ hn ih =>
    rw [List.filter_cons]
    split
    · exact .join ih (fun hr => hn (hr.mono (fun _ hv => (List.mem_filter.mp hv).1)))
    · exact ih

variable [DecidableEq V] [Fintype V]

def part (L : List (Edge V)) (x : V) : Finset V :=
  univ.filter fun y => label L x = label L y

theorem mem_part : y ∈ part L x ↔ Reach L x y := by simp [part,reach_iff]

theorem mem_own (L : List (Edge V)) (x : V) : x ∈ part L x :=
  mem_part.mpr (Reach.refl _ _)

theorem Reach.side (h : Reach L x y) (z : V) : x ∈ part L z ↔ y ∈ part L z := by
  rw [mem_part,mem_part]
  exact ⟨fun hx => hx.trans h,fun hy => hy.trans h.symm⟩

theorem part_disjoint (hne : ¬ Reach U x y) : Disjoint (part U x) (part U y) := by
  apply disjoint_left.mpr
  intro z hx hy
  exact hne ((mem_part.mp hx).trans (mem_part.mp hy).symm)

def Bound (N i : ℕ) (L : List (Edge V)) : Prop :=
  ∀ x, 2^i * (part L x).card ≤ N

variable {N i : ℕ}

theorem Bound.mono (h : Bound N i L) (hu : U ⊆ L) : Bound N i U := by
  intro x
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (h x)
  exact fun _ hy => mem_part.mpr ((mem_part.mp hy).mono hu)

def smaller (U : List (Edge V)) (e : Edge V) :=
  if (part U e.1).card ≤ (part U e.2).card then e.1 else e.2

theorem Bound.half (h : Bound N i (e::U)) (hne : ¬ Reach U e.1 e.2) :
    2^(i+1) * (part U (smaller U e)).card ≤ N := by
  have hu : part U e.1 ∪ part U e.2 ⊆ part (e::U) e.1 := by
    intro z hz
    apply mem_part.mpr
    rcases mem_union.mp hz with hx | hy
    · exact (mem_part.mp hx).keep _
    · exact (Reach.edge (List.mem_cons_self ..)).trans ((mem_part.mp hy).keep _)
  have hs : 2 * (part U (smaller U e)).card ≤ (part U e.1 ∪ part U e.2).card := by
    rw [card_union_of_disjoint (part_disjoint hne)]
    unfold smaller
    split <;> omega
  rw [Nat.pow_succ,Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul_left _ (hs.trans (card_le_card hu))) (h e.1)

theorem Forest.cut_half (h : Forest L) (he : e ∈ L) (hb : Bound N i L) :
    2^(i+1) * (part (L.erase e) (smaller (L.erase e) e)).card ≤ N :=
  (hb.mono (List.perm_cons_erase he).symm.subset).half (h.bridge he)

/-- The level bound rules out a nonempty component above log₂ N. -/
theorem Bound.level_le (h : Bound N i L) (x : V) : 2^i ≤ N :=
  le_trans (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨x,mem_own L x⟩)) (h x)

end UMP.Connect
