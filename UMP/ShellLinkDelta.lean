import UMP.ConnectBridge
import UMP.ShellLinkBook

/-! # Translating contact changes into simple cover edits (§5.6)

The same universe of possible contacts is filtered before and after
an update. Parallel occurrences are allowed. Even when several contacts
change together, we charge at most three path edits per changed spoke.
-/

namespace UMP.Connect.Tower
open Finset
variable {V W : Type} [DecidableEq V] [Fintype V]

def delta (p q : List (Edge V)) : Edit V := ⟨p.diff q,q.diff p⟩
def dist (p q : List (Edge V)) := (delta p q).size

theorem count_sum (p : List (Edge V)) : ∑ e, p.count e = p.length := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.count_cons,beq_iff_eq,sum_add_distrib,ih,List.length_cons]
    simp

theorem dist_sum (p q : List (Edge V)) :
    dist p q = ∑ e, ((p.count e - q.count e) + (q.count e - p.count e)) := by
  unfold dist delta Edit.size
  dsimp only
  rw [← count_sum,← count_sum (q.diff p),← sum_add_distrib]
  simp only [List.count_diff]

theorem dist_same (l : List (Edge V)) : dist l l = 0 := by
  simp [dist_sum]

omit [Fintype V] in
theorem dist_comm (p q : List (Edge V)) : dist p q = dist q p := Nat.add_comm _ _

theorem dist_triangle (p q r : List (Edge V)) : dist p r ≤ dist p q + dist q r := by
  rw [dist_sum,dist_sum,dist_sum,← sum_add_distrib]
  exact sum_le_sum fun e _ => by omega

theorem dist_append (p q s t : List (Edge V)) :
    dist (p++s) (q++t) ≤ dist p q + dist s t := by
  rw [dist_sum,dist_sum,dist_sum,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [List.count_append,List.count_append]
  omega

theorem head_cost (x : Edge V) (p : List (Edge V)) : dist p (x::p) ≤ 1 := by
  rw [dist_sum]
  calc
    _ ≤ ∑ e : Edge V, if e = x then (1:ℕ) else 0 := by
      apply sum_le_sum
      intro e _
      simp only [List.count_cons,beq_iff_eq]
      split_ifs <;> grind
    _ = 1 := by simp

theorem spoke_cost (p q : List V) (x : V) :
    dist (path (p++q)) (path (p++x::q)) ≤ 3 := by
  let e := splice p.getLast? q.head? x
  refine le_trans ?_ (splice_size p.getLast? q.head? x)
  rw [dist_sum,path_append,through]
  change _ ≤ e.lose.length + e.gain.length
  rw [← count_sum,← count_sum e.gain,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  simp only [List.count_append,e,splice]
  omega

def flips {X : Type} (l : List X) (a b : X → Bool) :=
  (l.filter fun x => a x != b x).length

theorem direct_cost (l : List (Edge V)) (a b : Edge V → Bool) :
    dist (l.filter a) (l.filter b) ≤ flips l a b := by
  induction l with
  | nil => exact (dist_same []).le
  | cons x xs ih =>
    have ab := dist_triangle (x::xs.filter a) (xs.filter a) (xs.filter b)
    have ba := dist_triangle (xs.filter a) (xs.filter b) (x::xs.filter b)
    have left := head_cost x (xs.filter a)
    have right := head_cost x (xs.filter b)
    rw [dist_comm] at left
    have both := dist_append [x] [x] (xs.filter a) (xs.filter b)
    rw [dist_same] at both
    simp only [List.singleton_append] at both
    unfold flips at *
    cases ha : a x <;> cases hb : b x <;> simp [ha,hb] <;> omega

theorem path_cost (l : List V) (a b : V → Bool) (p : List V) :
    dist (path (p++l.filter a)) (path (p++l.filter b)) ≤ 3*flips l a b := by
  induction l generalizing p with
  | nil => simp [dist_same]
  | cons x xs ih =>
    have left := spoke_cost p (xs.filter a) x
    have right := spoke_cost p (xs.filter b) x
    rw [dist_comm] at left
    have ab := dist_triangle (path (p++x::xs.filter a)) (path (p++xs.filter a)) (path (p++xs.filter b))
    have ba := dist_triangle (path (p++xs.filter a)) (path (p++xs.filter b)) (path (p++x::xs.filter b))
    have both := ih (p++[x])
    have neither := ih p
    simp only [List.append_assoc,List.singleton_append] at both
    unfold flips at *
    cases ha : a x <;> cases hb : b x <;> simp only [List.filter_cons,ha,hb] <;>
      simp <;> omega

structure Mask (V W : Type) where
  direct : Edge V → Bool
  star : W → V → Bool

def Mask.clip (p : Mask V W) (G : Graph V W) : Graph V W :=
  ⟨G.direct.filter p.direct,fun w => (G.star w).filter (p.star w)⟩

def changed (G : Graph V W) (p q : Mask V W) (order : List W) :=
  flips G.direct p.direct q.direct +
    (order.map fun w => flips (G.star w) (p.star w) (q.star w)).sum

theorem changed_bound (G : Graph V W) (p q : Mask V W) (order : List W) :
    dist ((p.clip G).records order) ((q.clip G).records order) ≤ 3*changed G p q order := by
  have stars : dist (order.flatMap fun w => path ((p.clip G).star w))
      (order.flatMap fun w => path ((q.clip G).star w)) ≤
      3*(order.map fun w => flips (G.star w) (p.star w) (q.star w)).sum := by
    induction order with
    | nil => exact (dist_same []).le
    | cons w t ih =>
      simp only [List.flatMap_cons,List.map_cons,List.sum_cons,Nat.mul_add]
      apply (dist_append ..).trans
      exact Nat.add_le_add (path_cost (G.star w) (p.star w) (q.star w) []) ih
  rw [Graph.records,Graph.records,changed,Nat.mul_add]
  apply (dist_append ..).trans
  exact Nat.add_le_add ((direct_cost G.direct p.direct q.direct).trans
    (Nat.le_mul_of_pos_left _ (by decide))) stars

end UMP.Connect.Tower
