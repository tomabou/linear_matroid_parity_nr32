import UMP.CoverTest

/-!
# Coordinates for guards with an arbitrary direction per selected pair
-/

namespace UMP.Cover.Lines
open Dictionary Augment

variable {F : Type} [Field F] {n r : ℕ} {s : Selection n} {Z : Finset (Fin r)}

def NZ (v : F × F) : Prop := v.1 ≠ 0 ∨ v.2 ≠ 0
def Aligned (v w : F × F) : Prop := v.1 * w.2 = v.2 * w.1

structure Block (F : Type) where
  a : F
  b : F
  c : F
  d : F
  deriving DecidableEq

def act (B : Block F) (w : F × F) : F × F :=
  (B.a*w.1 + B.b*w.2, B.c*w.1 + B.d*w.2)

abbrev Data (F : Type) (s : Selection n) (Z : Finset (Fin r)) :=
  Matrix (Index s Z) (Fin n × Bool) F

def block (M : Data F s Z) (i : ↥s) (j : Fin n) : Block F :=
  ⟨M (.inl (i,false)) (j,false), M (.inl (i,false)) (j,true),
    M (.inl (i,true)) (j,false), M (.inl (i,true)) (j,true)⟩

def single (M : Data F s Z) (z : ↥Z) (j : Fin n) (w : F × F) : F :=
  M (.inr z) (j,false) * w.1 + M (.inr z) (j,true) * w.2

def Valid (M : Data F s Z) (v : ↥s → F × F) (w : Fin n → F × F) :=
  (∀ i, NZ (v i)) ∧ (∀ j, NZ (w j)) ∧ (∀ z j, single M z j (w j) = 0) ∧
    ∀ i j, Aligned (v i) (act (block M i j) (w j))

end UMP.Cover.Lines
