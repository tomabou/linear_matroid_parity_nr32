import UMP.TwoSatParallel

/-!
# Positive equality clauses over a finite palette

Each atom asks a variable to take a single prescribed value. There are
two atoms per clause. Only variables appearing in the input are visited.
-/

namespace UMP.ColorSat

abbrev Clause (V D : Type) := (V × D) × (V × D)

variable {V D : Type}

def Holds (f : V → D) (c : Clause V D) : Prop :=
  f c.1.1 = c.1.2 ∨ f c.2.1 = c.2.2

def Sat (C : List (Clause V D)) (f : V → D) : Prop :=
  ∀ c ∈ C, Holds f c

variable [DecidableEq D]

/-- When this atom is true all other values must have false bits.
There is no requirement that a variable have any true bit. -/
def ban (values : List D) (p : V × D) : List (TwoSat.Clause (V × D)) :=
  (values.filter fun d => d != p.2).map fun d => ((p,false),((p.1,d),false))

def emit (values : List D) (c : Clause V D) : List (TwoSat.Clause (V × D)) :=
  ((c.1,true),(c.2,true)) :: (ban values c.1 ++ ban values c.2)

def encode (values : List D) (C : List (Clause V D)) : List (TwoSat.Clause (V × D)) :=
  C.flatMap (emit values)

def bits (f : V → D) (p : V × D) : Bool :=
  decide (f p.1 = p.2)

variable [Inhabited D]

def first (q : D → Bool) : List D → D
  | [] => default
  | d :: ds => if q d then d else first q ds

def decode (values : List D) (g : V × D → Bool) (x : V) : D :=
  first (fun d => g (x,d)) values

variable [DecidableEq V]

def solve (values : List D) (C : List (Clause V D)) : Option (V → D) :=
  (TwoSat.Parallel.solve (encode values C)).map (decode values)

end UMP.ColorSat
