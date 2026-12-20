import UMP.ColorSatDefs

/-!
# Equality clauses with permutation constraints

An edge (x,y,e) requires the value at x to be e applied to the value
at y. Each variable stores a representative and a permutation taking
the representative's value to its own. Processing a new edge may
identify two representatives. All original edges are checked again
as unary conditions at the end, including self edges and cycles.
-/

namespace UMP.ColorPerm
open ColorSat

abbrev Edge (V D : Type) := V × V × Equiv.Perm D
abbrev Reps (V D : Type) := V → V × Equiv.Perm D

variable {V D : Type}

def Holds (p : Edge V D) (f : V → D) : Prop :=
  f p.1 = p.2.2 (f p.2.1)

def PermSat (P : List (Edge V D)) (f : V → D) : Prop :=
  ∀ p ∈ P, Holds p f

def Sat (C : List (Clause V D)) (P : List (Edge V D)) (f : V → D) : Prop :=
  ColorSat.Sat C f ∧ PermSat P f

def initial : Reps V D := fun i => (i,Equiv.refl D)

def decode (σ : Reps V D) (g : V → D) (i : V) : D :=
  (σ i).2 (g (σ i).1)

/-- Change the edge to representative coordinates. -/
def twist (σ : Reps V D) (p : Edge V D) : Equiv.Perm D :=
  ((σ p.2.1).2.trans p.2.2).trans (σ p.1).2.symm

def rewriteAtom (σ : Reps V D) (a : V × D) : V × D :=
  ((σ a.1).1,(σ a.1).2.symm a.2)

def rewriteClause (σ : Reps V D) (c : Clause V D) : Clause V D :=
  (rewriteAtom σ c.1,rewriteAtom σ c.2)

def clauses (σ : Reps V D) (C : List (Clause V D)) : List (Clause V D) :=
  C.map (rewriteClause σ)

/-- Only the representative on the left is needed once both ends coincide. -/
def restrictions (σ : Reps V D) (P : List (Edge V D)) : List (V × Equiv.Perm D) :=
  P.map fun p => ((σ p.1).1,twist σ p)

variable [DecidableEq V]

/-- Self edges leave the representation unchanged. A genuine join
postcomposes the new constraint with the old decoding map. -/
def link (σ : Reps V D) (p : Edge V D) : Reps V D :=
  let x := (σ p.1).1
  let y := (σ p.2.1).1
  if x = y then σ else
    let e := twist σ p
    fun i =>
      let z := σ i
      if z.1 = x then (y,e.trans z.2) else z

def build (P : List (Edge V D)) : Reps V D :=
  P.foldl link initial

variable [DecidableEq D]

def allowed (U : List (V × Equiv.Perm D)) (i : V) (d : D) : Bool :=
  U.all fun z => if i = z.1 then decide (d = z.2 d) else true

end UMP.ColorPerm
