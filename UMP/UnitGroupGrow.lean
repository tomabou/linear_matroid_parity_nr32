import UMP.UnitGroupBatch
import UMP.UnitMachine

/-! # Preparing a grow step and postponing the group writes -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}

open HI HI.Config HI.Reverse HI.Reverse.Heads
variable (a : Axis V m) [DecidableEq V] (u : Data V m) (g : Groups V m)


/-- The numerical update reads the old directory. The join requests
remain pending until that update has finished. -/
structure Pending (V : Type) (m : ℕ) where
  state : Data V m
  pivot : Option (Step2 V × V)
  joins : Option (V × List V)
  cost : ℕ

def commit (q : Pending V m) :=
  match q.joins with
  | none => (g,0)
  | some (b,l) => fuse a b l g

def action (q : Pending V m) : Act V :=
  let z := commit a g q
  ⟨desk a q.state z.1,q.pivot,q.cost+z.2⟩

theorem after_eq (b : V) (l : List V) :
    (desk a u g).clear b l =
      (desk a u (fuse a b l g).1,(fuse a b l g).2) := by
  have e : (desk a u g).dir = directory a g := rfl
  rw [Desk.clear,e,← fuse_eq]
  rfl

def lower (t : Trail V) (y z : V) (both : Bool) :=
  let l := bornList y z both
  let f := fun x => if x = z then t.extend y z else t.extend z y
  applyJobs a u l [z] (jobs f l)

theorem lower_eq (t : Trail V) (y z : V) (both : Bool) :
    desk a (lower a u t y z both) g = (desk a u g).lower t y z both := by
  rw [lower,applyJobs_eq]; rfl

def grow (c : Config V) (k : ℕ) (x y : V) (both : Bool) : Pending V m :=
  let z := c.mate y
  let t := read a u.word x
  let v := prepare a u x y z
  if both then
    let d := (desk a u g).make c x y (c.pair y)
    let w := record a (lower a (pivot a v d) t y z true) d.bud k
    ⟨w,some (d,z),some (d.bud,[d.bud,d.tip,y,z]),1400+160*t.line.length⟩
  else
    ⟨lower a v t y z false,none,some (y,[z]),800+80*t.line.length⟩

theorem grow_eq (c : Config V) (k : ℕ) (x y : V) (both : Bool) :
    action a g (grow a u g c k x y both) = UnitSearch.grow c (desk a u g) k x y both := by
  have word : (desk a u g).word = read a u.word := rfl
  cases both <;>
    simp only [action,commit,grow,UnitSearch.grow,Bool.false_eq_true,ite_true,ite_false,
      word,← prepare_eq,← pivot_eq,← lower_eq,← record_eq,after_eq]

end UMP.UnitSearch.Direct
