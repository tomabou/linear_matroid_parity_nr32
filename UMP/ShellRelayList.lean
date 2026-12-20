import UMP.ShellLiveFrame
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Extract a family of signed rows from membership tests

Each slot emits at most one vector, either its unit or its difference
against one later slot. No enumeration of commitments is performed.
-/

namespace UMP.Shell.Relay

open UMP.Shell.Phase
variable {K X H E J : Type} [Field K] [AddCommGroup X] [Module K X]
    {x : H → X} {D : Submodule K X} {test : X → Bool} {scalars : List K}
    {slots : List H} {i j : H}

def choices (l : List H) (q : List K) := l.flatMap fun j => q.map fun a => (j,a)

def probe (x : H → X) (test : X → Bool) (q : List K) (i : H) (l : List H) :=
  if test (x i) then [x i] else
    match (choices l q).find? fun p => test (x i - p.2 • x p.1) with
    | none => []
    | some p => [x i - p.2 • x p.1]

def rows (x : H → X) (test : X → Bool) (q : List K) : List H → List X
  | [] => []
  | i :: l => probe x test q i l ++ rows x test q l

structure Reads (D : Submodule K X) (test : X → Bool) (q : List K) : Prop where
  answer : ∀ y, test y ↔ y ∈ D
  all : ∀ a, a ∈ q

theorem probe_cases (a : Reads D test scalars) (x : H → X) (i : H) (l : List H) :
    probe x test scalars i l = [] ∨
    (probe x test scalars i l = [x i] ∧ x i ∈ D) ∨
    ∃ j ∈ l, ∃ c : K, probe x test scalars i l = [x i - c • x j] ∧ x i - c • x j ∈ D := by
  unfold probe
  split
  · next h => exact .inr (.inl ⟨rfl,(a.answer _).mp h⟩)
  · split
    · exact .inl rfl
    · next p hp =>
      obtain ⟨j,hj,u⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hp)
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp u
      exact .inr (.inr ⟨j,hj,c,rfl,(a.answer _).mp (List.find?_some (p := fun p : H × K => test (x i - p.2 • x p.1)) hp)⟩)

theorem probe_found (a : Reads D test scalars) (free : x i ∉ D)
    (m : j ∈ slots) (link : Linked x D i j) :
    ∃ k ∈ slots, ∃ c : K, c ≠ 0 ∧ x i - c • x k ∈ D ∧
      x i - c • x k ∈ probe x test scalars i slots := by
  have live : probe x test scalars i slots ≠ [] := by
    unfold probe
    split
    · simp
    · split
      · next h =>
        obtain ⟨c,_,hc⟩ := link
        have p : (j,c) ∈ choices slots scalars :=
          List.mem_flatMap.mpr ⟨j,m,List.mem_map.mpr ⟨c,a.all c,rfl⟩⟩
        exact ((List.find?_eq_none.mp h _ p) ((a.answer _).mpr hc)).elim
      · simp
  rcases probe_cases a x i slots with h|⟨_,h⟩|⟨k,hk,c,e,hc⟩
  · exact (live h).elim
  · exact (free h).elim
  refine ⟨k,hk,c,?_,hc,by simp [e]⟩
  rintro rfl
  exact free (by simpa using hc)

def space (x : H → X) (test : X → Bool) (q : List K) (l : List H) :=
  Submodule.span K {v | v ∈ rows x test q l}

theorem space_tail : space x test scalars slots ≤ space x test scalars (i :: slots) := by
  exact Submodule.span_mono fun v h => List.mem_append_right _ h

theorem space_sub (a : Reads D test scalars) (x : H → X) (l : List H) :
    space x test scalars l ≤ D := by
  induction l with
  | nil => simp [space,rows]
  | cons i l ih =>
    apply Submodule.span_le.mpr
    intro y hy
    rcases List.mem_append.mp (show y ∈ probe x test scalars i l ++ rows x test scalars l from hy)
      with h|h
    · rcases probe_cases a x i l with e|⟨e,k⟩|⟨j,_,c,e,k⟩ <;> simp [e] at h
      · exact h.symm ▸ k
      · exact h.symm ▸ k
    · exact ih (Submodule.subset_span h)

end UMP.Shell.Relay
