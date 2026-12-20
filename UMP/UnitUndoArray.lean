import UMP.UnitSlotCells

/-! # Reversing the diary with explicit vector slots and ordered destination lists -/
namespace UMP.UnitSearch.Undo
open UnitWall.Packed HI HI.Reverse HI.Reverse.Heads HI.PhaseLink
set_option synthInstance.maxSize 4096
variable {X V F : Type} {n r N : ℕ}

def prepend [DecidableEq V] (x : V) (a : (V → List V) × ℕ) :
    List V → (V → List V) × ℕ
  | [] => a
  | y::ys =>
    let z := prepend x a ys
    (Function.update z.1 y (x :: z.1 y),z.2+1)

theorem step [DecidableEq V] (f : V × V → List V) (p : V × V) (l : List (V × V)) :
    buckets f (p::l) = prepend p.1 (buckets f l) (f p) := by
  rw [buckets]
  generalize f p = xs
  induction xs with
  | nil => rfl
  | cons y l ih => rw [prepend,← ih]; rfl

abbrev Table (n r N : ℕ) := (place n r N).Store (List (Site n r N)) × ℕ

def push (x : Site n r N) (a : Table n r N) :
    List (Site n r N) → Table n r N
  | [] => a
  | y::ys =>
    let z := push x a ys
    let k := (place n r N).get [] z.1 y
    ((place n r N).set z.1 y (x::k),z.2+1)

def view (t : Table n r N) :=
  ((place n r N).get [] t.1,t.2)

theorem push_eq (x : Site n r N) (a : Table n r N) (ys : List (Site n r N)) :
    view (push x a ys) = prepend x (view a) ys := by
  induction ys with
  | nil => rfl
  | cons y l ih =>
    rw [push,prepend,← ih]
    simp only [view,UnitFold.Packed.Range.get_set _ _ _ _ _ (place_fit y)]

variable (f : Site n r N × Site n r N → List (Site n r N))

def bins : List (Site n r N × Site n r N) → Table n r N
  | [] => ((place n r N).blank [],0)
  | p::l => push p.1 (bins l) (f p)

theorem bins_eq (l : List (Site n r N × Site n r N)) :
    view (bins f l) = buckets f l := by
  induction l with
  | nil => rw [bins,view,UnitFold.Packed.Range.get_blank]; rfl
  | cons p l ih => rw [bins,push_eq,ih,step]

end UMP.UnitSearch.Undo
