import UMP.ConnectForest
import Mathlib.Data.Fintype.Card

/-!
# Exact multiplicities for edit batches and a sharp forest size bound
-/

namespace UMP.Connect

variable {V : Type} [DecidableEq V] {s : State V}

def addAll (s : State V) : List (Edge V) → State V
  | [] => s
  | e :: L => add (addAll s L) e

def dropAll (s : State V) : List (Edge V) → State V
  | [] => s
  | e :: L => drop (dropAll s L) e

theorem Valid.addAll (h : Valid s) (L : List (Edge V)) : Valid (Connect.addAll s L) := by
  induction L with
  | nil => exact h
  | cons e _ ih => exact ih.add e

theorem Valid.dropAll (h : Valid s) (L : List (Edge V)) : Valid (Connect.dropAll s L) := by
  induction L with
  | nil => exact h
  | cons e _ ih => exact ih.drop e

theorem addAll_count (s : State V) (L : List (Edge V)) (e : Edge V) :
    (addAll s L).edges.count e = s.edges.count e + L.count e := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [addAll,(add_edges _ _).count_eq,List.count_cons,List.count_cons,ih]
    omega

theorem dropAll_count (s : State V) (L : List (Edge V)) (e : Edge V) :
    (dropAll s L).edges.count e = s.edges.count e - L.count e := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [dropAll,(drop_edges _ _).count_eq,List.count_erase,List.count_cons,ih,Nat.sub_sub]

structure Edit (V : Type) where
  lose : List (Edge V)
  gain : List (Edge V)

def Edit.size (p : Edit V) := p.lose.length + p.gain.length

def Edit.run (p : Edit V) (s : State V) := addAll (dropAll s p.lose) p.gain

theorem Valid.run (h : Valid s) (p : Edit V) : Valid (p.run s) :=
  (h.dropAll p.lose).addAll p.gain

theorem Edit.count (p : Edit V) (s : State V) (e : Edge V) :
    (p.run s).edges.count e = s.edges.count e - p.lose.count e + p.gain.count e := by
  rw [Edit.run,addAll_count,dropAll_count]

def init (L : List (Edge V)) := addAll (empty V) L

theorem init_valid (L : List (Edge V)) : Valid (init L) := empty_valid.addAll _

theorem init_edges (L : List (Edge V)) : (init L).edges.Perm L := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons e L ih => exact (add_edges _ _).trans (ih.cons e)

theorem root (L : List (Edge V)) (x : V) : label L (label L x) = label L x :=
  (reach_iff.mp (reach_label L x)).symm

section
open Finset
variable [Fintype V]

def roots (L : List (Edge V)) := univ.filter fun x => label L x = x

theorem mem_roots {L : List (Edge V)} {x : V} : x ∈ roots L ↔ label L x = x := by
  simp [roots]

theorem join_roots {e : Edge V} {L : List (Edge V)} (hn : ¬ Reach L e.1 e.2) :
    roots (e::L) = (roots L).erase (label L e.1) := by
  have hne := mt reach_iff.mpr hn
  ext x
  rw [mem_erase,mem_roots,mem_roots]
  dsimp only [label,link]
  have hr := root L e.2
  split <;> grind

theorem Forest.size {L : List (Edge V)} (h : Forest L) :
    L.length + (roots L).card = Fintype.card V := by
  induction h with
  | nil => simp [roots,label]
  | @join e L _ hn ih =>
    rw [join_roots hn,List.length_cons]
    have hm : label L e.1 ∈ roots L := mem_roots.mpr (root _ _)
    have := card_erase_add_one hm
    omega

theorem Valid.tree_le (h : Valid s) : s.tree.length ≤ Fintype.card V := by
  have := h.acyclic.size
  omega

end
end UMP.Connect
