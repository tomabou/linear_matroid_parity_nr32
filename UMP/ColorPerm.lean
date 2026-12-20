import UMP.ColorPermReduce
import UMP.ColorDomain

/-!
# Solving positive color clauses and permutation equations

One pass over the equations links variables. After converting the
clauses and testing for fixed points, a single unary-domain instance
suffices. Variables outside the input need no enumeration. The size
and Boolean-search bounds below concern the reduced instance. They
do not measure the cost of computing the representatives or domains.
-/

namespace UMP.ColorPerm
open ColorSat (Clause)

variable {V D : Type} [DecidableEq V] [DecidableEq D]
    {C : List (Clause V D)} {P : List (Edge V D)} {values : List D} {f : V → D}

def encode (values : List D) (C : List (Clause V D)) (P : List (Edge V D)) :=
  let σ := build P
  let U := restrictions σ P
  ColorDomain.encode values (U.map Prod.fst) (clauses σ C) (allowed U)

theorem encode_length (values : List D) (C : List (Clause V D)) (P : List (Edge V D)) :
    (encode values C P).length ≤ (1+2*values.length)*C.length + values.length*P.length := by
  unfold encode
  let U := restrictions (build P) P
  simpa only [List.length_map,clauses_length,restrictions_length,U] using
    (ColorDomain.encode_length values (U.map Prod.fst) (clauses (build P) C) (allowed U))

theorem run_count (values : List D) (C : List (Clause V D)) (P : List (Edge V D)) :
    2*(TwoSat.Parallel.run (encode values C P)).2 ≤
      12*((1+2*values.length)*C.length + values.length*P.length) :=
  (TwoSat.Parallel.run_count _).trans (Nat.mul_le_mul_left _ (encode_length values C P))

variable [Inhabited D]

theorem solve_spec (values : List D) (hv : ∀ d, d ∈ values)
    (C : List (Clause V D)) (P : List (Edge V D)) :
    match solve values C P with
    | some f => Sat C P f
    | none => ∀ f, ¬ Sat C P f := by
  let σ := build P
  let U := restrictions σ P
  have hs := ColorDomain.solve_spec values hv (U.map Prod.fst) (covered U) (clauses σ C)
  dsimp only [solve]
  generalize hq : ColorDomain.solve values (U.map Prod.fst) (clauses σ C) (allowed U) = q at hs ⊢
  cases q with
  | none =>
    exact fun f h => hs f (reduce_complete h)
  | some g =>
    exact (reduce_iff C P g).mp hs

theorem sound (hv : ∀ d, d ∈ values) (h : solve values C P = some f) :
    Sat C P f := by
  have hs := solve_spec values hv C P
  rw [h] at hs
  exact hs

theorem complete (hv : ∀ d, d ∈ values) (h : Sat C P f) :
    ∃ g, solve values C P = some g := by
  have hs := solve_spec values hv C P
  cases he : solve values C P with
  | some g => exact ⟨g,rfl⟩
  | none =>
    rw [he] at hs
    exact False.elim (hs f h)

theorem unsat_iff (hv : ∀ d, d ∈ values) :
    solve values C P = none ↔ ∀ f, ¬ Sat C P f := by
  constructor
  · intro he
    have hs := solve_spec values hv C P
    rw [he] at hs
    exact hs
  · intro h
    cases e : solve values C P with
    | none => rfl
    | some g => exact (h g (sound hv e)).elim

end UMP.ColorPerm
