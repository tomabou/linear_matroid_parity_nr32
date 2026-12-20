import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-! # Binary Boolean clauses -/

namespace UMP.TwoSat

abbrev Lit (V : Type) := V × Bool
abbrev Clause (V : Type) := Lit V × Lit V

variable {V : Type}

def Holds (f : V → Bool) (c : Clause V) : Prop :=
  f c.1.1 = c.1.2 ∨ f c.2.1 = c.2.2

def Sat (C : List (Clause V)) (f : V → Bool) : Prop :=
  ∀ c ∈ C, Holds f c

end UMP.TwoSat
