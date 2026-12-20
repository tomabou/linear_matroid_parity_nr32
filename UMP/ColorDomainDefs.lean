import UMP.ColorSat

/-! # Unary restrictions for positive equality clauses -/

namespace UMP.ColorDomain
open ColorSat (Clause)
variable {V D : Type}

def Sat (C : List (Clause V D)) (ok : V → D → Bool) (f : V → D) : Prop :=
  ColorSat.Sat C f ∧ ∀ x, ok x (f x) = true

/-- One negative unit clause per forbidden value. -/
def forbid (values : List D) (ok : V → D → Bool) (x : V) :
    List (TwoSat.Clause (V × D)) :=
  (values.filter fun d => !ok x d).map fun d => (((x,d),false),((x,d),false))

def inhabited (values : List D) (vars : List V) (ok : V → D → Bool) : Bool :=
  vars.all fun x => values.any (ok x)

def encode [DecidableEq D] (values : List D) (vars : List V)
    (C : List (Clause V D)) (ok : V → D → Bool) :=
  ColorSat.encode values C ++ vars.flatMap (forbid values ok)

def paint [Inhabited D] (values : List D) (ok : V → D → Bool)
    (g : V × D → Bool) (x : V) : D :=
  let d := ColorSat.decode values g x
  if ok x d then d else ColorSat.first (ok x) values

def solve [Inhabited D] [DecidableEq D] [DecidableEq V]
    (values : List D) (vars : List V) (C : List (Clause V D)) (ok : V → D → Bool) :
    Option (V → D) :=
  if inhabited values vars ok then
    (TwoSat.Parallel.solve (encode values vars C ok)).map (paint values ok)
  else none

end UMP.ColorDomain
