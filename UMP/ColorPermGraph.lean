import UMP.ColorPermDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Adjacency lists for permutation equations

Each original equation produces two arcs with inverse labels. The
charge is the number of adjacency entries stored at a given set of
vertices. Multiplicities and loops are counted.
-/

namespace UMP.ColorPerm.Walk
open Finset

abbrev Arc (V D : Type) := V × Equiv.Perm D
abbrev Graph (V D : Type) := V → List (Arc V D)

variable {V D : Type}

def weight (G : Graph V D) (S : Finset V) := ∑ x ∈ S, (G x).length

variable [DecidableEq V]

def add (G : Graph V D) (x : V) (a : Arc V D) : Graph V D :=
  let xs := G x
  Function.update G x (a :: xs)

def graph : List (Edge V D) → Graph V D
  | [] => fun _ => []
  | p :: P => add (add (graph P) p.1 (p.2.1,p.2.2.symm)) p.2.1 (p.1,p.2.2)

theorem add_mem (G : Graph V D) (i : V) (z : Arc V D) (x : V) (a : Arc V D) :
    a ∈ add G i z x ↔ x = i ∧ a = z ∨ a ∈ G x := by
  by_cases h : x = i <;> simp [add,h]

theorem mem_graph (P : List (Edge V D)) (x : V) (a : Arc V D) :
    a ∈ graph P x ↔ ∃ p ∈ P,
      (x = p.2.1 ∧ a = (p.1,p.2.2)) ∨ (x = p.1 ∧ a = (p.2.1,p.2.2.symm)) := by
  induction P with
  | nil => simp [graph]
  | cons p P ih =>
    rw [graph,add_mem,add_mem,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,or_assoc]

theorem reverse {P : List (Edge V D)} {x : V} {a : Arc V D} (ha : a ∈ graph P x) :
    ∃ b ∈ graph P a.1, b.1 = x := by
  obtain ⟨p,hp,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (mem_graph _ _ _).mp ha
  · exact ⟨_,(mem_graph _ _ _).mpr ⟨p,hp,.inr ⟨rfl,rfl⟩⟩,rfl⟩
  · exact ⟨_,(mem_graph _ _ _).mpr ⟨p,hp,.inl ⟨rfl,rfl⟩⟩,rfl⟩

theorem respects {P : List (Edge V D)} {f : V → D} (hf : PermSat P f)
    {x : V} {a : Arc V D} (ha : a ∈ graph P x) : f a.1 = a.2 (f x) := by
  obtain ⟨p,hp,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (mem_graph _ _ _).mp ha
  · exact hf p hp
  · exact (Equiv.eq_symm_apply _).mpr (hf p hp).symm

theorem weight_add (G : Graph V D) (S : Finset V) (x : V) (a : Arc V D) :
    weight (add G x a) S = weight G S + if x ∈ S then 1 else 0 := by
  have h (y : V) : (add G x a y).length = (G y).length + if x = y then 1 else 0 := by
    by_cases he : y = x <;> simp [add,he,Ne.symm]
  simp only [weight,h,sum_add_distrib,sum_ite_eq]

theorem weight_bound (P : List (Edge V D)) (S : Finset V) :
    weight (graph P) S ≤ 2*P.length := by
  induction P with
  | nil => simp [weight,graph]
  | cons p P ih =>
    rw [graph,weight_add,weight_add,List.length_cons]
    split <;> split <;> omega

end UMP.ColorPerm.Walk
