import UMP.TwoSatCost
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Stored implication lists and a bound on any sum of outdegrees

Adding an arc reads the current destination list once and prepends a
single cell. Duplicate clauses are allowed and counted with multiplicity.
The abstract charge is in adjacency and set operations. The time taken
by the concrete finite map or index representation is separate.
-/

namespace UMP.TwoSat

open Finset
variable {V : Type} [DecidableEq V]

structure Graph (V : Type) where
  out : Lit V → List (Lit V)

namespace Graph

def add (g : Graph V) (x y : Lit V) : Graph V :=
  let zs := g.out x
  ⟨Function.update g.out x (y :: zs)⟩

def build : List (Clause V) → Graph V
  | [] => ⟨fun _ => []⟩
  | c :: cs => ((build cs).add (flip c.1) c.2).add (flip c.2) c.1

theorem add_mem (g : Graph V) (a b x y : Lit V) :
    y ∈ (g.add a b).out x ↔ x = a ∧ y = b ∨ y ∈ g.out x := by
  by_cases h : x = a <;> simp [add, h]

theorem build_mem (C : List (Clause V)) (x y : Lit V) :
    y ∈ (build C).out x ↔ ∃ c ∈ C, (x = flip c.1 ∧ y = c.2) ∨ (x = flip c.2 ∧ y = c.1) := by
  induction C with
  | nil => simp [build]
  | cons c cs ih =>
    rw [build,add_mem,add_mem,ih]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left,or_assoc,or_left_comm]

def charge (g : Graph V) (s : Finset (Lit V)) : ℕ :=
  ∑ x ∈ s, 2 * (g.out x).length

theorem charge_add (g : Graph V) (s : Finset (Lit V)) (a b : Lit V) :
    (g.add a b).charge s = g.charge s + if a ∈ s then 2 else 0 := by
  have h (x : Lit V) :
      2*((g.add a b).out x).length = 2*(g.out x).length + if x = a then 2 else 0 := by
    by_cases he : x = a <;> simp [he, add,Nat.mul_succ]
  simp only [charge, h, sum_add_distrib, sum_ite_eq']

theorem charge_bound (C : List (Clause V)) (s : Finset (Lit V)) :
    (build C).charge s ≤ 4*C.length := by
  induction C with
  | nil => simp [build,charge]
  | cons c cs ih =>
    rw [build,charge_add,charge_add,List.length_cons]
    split <;> split <;> omega

variable {g : Graph V} {C : List (Clause V)} {s : Finset (Lit V)} {f : V → Bool}

omit [DecidableEq V] in
def Forward (g : Graph V) (s : Finset (Lit V)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ g.out x, y ∈ s

theorem closed_of_forward (h : (build C).Forward s) : Closed C s := by
  intro c hc
  exact ⟨fun hx => h _ hx _ ((build_mem _ _ _).mpr ⟨c,hc,.inl ⟨rfl,rfl⟩⟩),
    fun hy => h _ hy _ ((build_mem _ _ _).mpr ⟨c,hc,.inr ⟨rfl,rfl⟩⟩)⟩

def Respects (g : Graph V) (f : V → Bool) : Prop :=
  ∀ x : Lit V, f x.1 = x.2 → ∀ y ∈ g.out x, f y.1 = y.2

theorem respects (h : Sat C f) : (build C).Respects f := by
  intro x hx y hy
  obtain ⟨c,hc,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (build_mem C x y).mp hy
  · exact (h _ hc).resolve_left (by
      change f c.1.1 = !c.1.2 at hx
      rw [hx]
      cases c.1.2 <;> decide)
  · exact (h _ hc).resolve_right (by
      change f c.2.1 = !c.2.2 at hx
      rw [hx]
      cases c.2.2 <;> decide)

end Graph
end UMP.TwoSat
