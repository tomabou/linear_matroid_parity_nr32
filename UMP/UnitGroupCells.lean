import UMP.UnitPadBill
import UMP.UnitGroupMeter

/-! # Both kinds of comparison with direct label and group loads -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}

open HI HI.Config HI.Reverse HI.Reverse.Heads HI.Meter
variable (a : Axis V m) [DecidableEq V] [Field F] [DecidableEq F] (p : Input V) (k h i j : ℕ)


def lowerCell (s : Live V F m) : Scored (Live V F m) V :=
  match (Queues.tape s.data.queue).read k i,p.targets[j]? with
  | some x,some y =>
    if (!read a s.data.seen y && !read a s.data.lit y) && edge s.grid.view x y then
      tick a s (grow a s.data s.groups p.conf k x y (edge s.grid.view x (p.conf.mate y)))
    else (.done s,200)
  | _,_ => (.done s,200)

def upperCell (s : Live V F m) : Scored (Live V F m) V :=
  match (Queues.tape s.data.queue).read h i,(Queues.tape s.data.queue).read (2*k+1-h) j with
  | some x,some y =>
    if edge s.grid.view x y && (name a s.groups x != name a s.groups y) then
      if (read a s.data.word x).root == (read a s.data.word y).root then
        merged a s p.conf p.width k x y
      else (.hit s k x y,200)
    else (.done s,200)
  | _,_ => (.done s,200)

theorem lowerCell_eq : Same (expose (F:=F) a)
    (lowerCell a p k i j) (UnitSearch.lowerCell p k i j) := by
  intro s
  have eq : (expose a s).desk.queue = (Queues.tape s.data.queue) := rfl
  rw [lowerCell,UnitSearch.lowerCell,eq]
  cases (Queues.tape s.data.queue).read k i with
  | none => rfl
  | some x =>
    cases p.targets[j]? with
    | none => rfl
    | some y =>
      have t : (expose a s).table = s.grid.view := rfl
      have z : (expose a s).desk.seen = read a s.data.seen := rfl
      have l : (expose a s).desk.lit = read a s.data.lit := rfl
      simp only [z,l,t]
      split
      · rw [tick_eq,grow_eq]; rfl
      rfl

theorem upperCell_eq : Same (expose (F:=F) a)
    (upperCell a p k h i j) (UnitSearch.upperCell p k h i j) := by
  intro s
  have eq : (expose a s).desk.queue = (Queues.tape s.data.queue) := rfl
  rw [upperCell,UnitSearch.upperCell,eq]
  cases (Queues.tape s.data.queue).read h i with
  | none => rfl
  | some x =>
    cases (Queues.tape s.data.queue).read (2*k+1-h) j with
    | none => rfl
    | some y =>
      have t : (expose a s).table = s.grid.view := rfl
      have z : (expose a s).desk.dir.name = name a s.groups := rfl
      have l : (expose a s).desk.word = read a s.data.word := rfl
      simp only [t,z,l]
      split
      · split
        · rw [merged_eq,tick_eq,shrink_eq]; rfl
        rfl
      rfl

end UMP.UnitSearch.Direct
