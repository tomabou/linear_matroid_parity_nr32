import UMP.UnitArrayPass

/-! # A bounded stack of nonempty list suffixes for each forest pass -/
namespace UMP.UnitPlanner.ArrayPass
open Shell.TreeBasis Shell.TreeBasis.Planner
variable {W X F : Type} {v : ℕ} (addr : W → Fin v)


/-- A frame only stores the head and a reference to the remaining list.
Pushing an adjacency list does not copy its entries. -/
abbrev Work (α : Type) := List (α × List α)

def push {α : Type} : List α → Work α → Work α
  | [],st => st
  | a::l,st => (a,l)::st

def flat {α : Type} : Work α → List α
  | [] => []
  | (p,l)::st => p::(l ++ flat st)

theorem flat_push {α : Type} (l : List α) (st : Work α) :
    flat (push l st) = l ++ flat st := by
  cases l <;> rfl

variable (a : Table W X v)

def drain (b : Bool) : ℕ → Frame W X v → Work (Pick W X) → Frame W X v × ℕ
  | 0,r,_ | _+1,r,[] => (r,0)
  | k+1,r,(p,l)::st =>
    let rest := push l st
    let z := if test addr r b p.dst then drain b k r rest
      else drain b k (step addr r b p) (push (a.get (addr p.dst)) rest)
    (z.1,z.2+1)

def complete (fuel : ℕ) : List (Pick W X) → Frame W X v → Frame W X v × ℕ
  | [],r => (r,0)
  | p::l,r =>
    if test addr r false p.src then complete fuel l r
    else
      let d := drain addr a false fuel (beginAt addr r p.src) (push (a.get (addr p.src)) [])
      let z := complete fuel l d.1
      (z.1,d.2+z.2)

variable [DecidableEq W] (inj : Function.Injective addr)
include inj

theorem drain_eq (b : Bool) (k : ℕ) (r : Frame W X v) (st : Work (Pick W X)) :
    Prod.map (view addr) id (drain addr a b k r st) =
      UnitPlanner.drain (a.get ∘ addr) b k (view addr r) (flat st) := by
  induction k generalizing r st with
  | zero => rfl
  | succ k ih =>
    cases st with
    | nil => rfl
    | cons p st =>
      rcases p with ⟨p,l⟩
      have stepTest : (view addr r).test b p.dst = test addr r b p.dst := rfl
      rw [drain,flat,UnitPlanner.drain,stepTest]
      split
      · have e := ih r (push l st)
        rw [flat_push] at e
        rw [← e]; rfl
      · have e := ih (step addr r b p) (push (a.get (addr p.dst)) (push l st))
        rw [flat_push,flat_push,step_eq addr inj] at e
        rw [Function.comp_apply,← e]; rfl

theorem complete_eq (k : ℕ) (ps : List (Pick W X)) (r : Frame W X v) :
    Prod.map (view addr) id (complete addr a k ps r) =
      UnitPlanner.complete (a.get ∘ addr) k ps (view addr r) := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    have t : (view addr r).test false p.src = test addr r false p.src := rfl
    rw [complete,UnitPlanner.complete,t]
    split
    · exact ih r
    have e := drain_eq addr a inj false k (beginAt addr r p.src) (push (a.get (addr p.src)) [])
    rw [flat_push,flat,List.append_nil,begin_eq addr inj] at e
    rw [Function.comp_apply,← e]
    simp only [Prod.map_fst,Prod.map_snd,id_eq,← ih]
    rfl

end UMP.UnitPlanner.ArrayPass
