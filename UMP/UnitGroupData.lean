import UMP.UnitQueueTape
import UMP.UnitGroupLink
import UMP.UnitDesk

/-! # Vector updates for labels, retirement, birth and trail pointers -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}


open HI HI.Config

structure Data (V : Type) (m : ℕ) where
  seen : Vector Bool m
  lit : Vector Bool m
  dead : Vector Bool m
  par : Vector V m
  word : Vector (Trail V) m
  age : Vector ℕ m
  time : ℕ
  used : ℕ
  queue : Queues.Levels V
  born : Vector (Option ℕ) m

variable (a : Axis V m)

def desk (u : Data V m) (d : Groups V m) : Desk V :=
  ⟨read a u.seen,read a u.lit,read a u.dead,read a u.par,read a u.word,
   read a u.age,u.time,u.used,Queues.tape u.queue,directory a d,read a u.born⟩

def write (f : V → X) : List V → Vector X m → Vector X m
  | [],t => t
  | x::l,t => write f l (setAt a t x (f x))

def stamp : ℕ → List V → Vector ℕ m → Vector ℕ m
  | _,[],t => t
  | b,x::l,t => stamp (b+1) l (setAt a t x b)

def start (c : Config V) : Data V m :=
  ⟨init a (fun _ => false),write a (fun _ => true) c.roots (init a (fun _ => false)),
    init a (fun _ => false),init a id,init a root,
    stamp a 0 c.roots (init a (fun _ => 0)),c.roots.length,0,(Queues.start c.roots).1,
    init a (fun _ => none)⟩

variable [DecidableEq V]

theorem write_eq (f : V → X) (l : List V) (t : Vector X m) :
    read a (write a f l t) = put (read a t) f l := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih => rw [write,ih,read_set,put_cons]

theorem stamp_eq (b : ℕ) (l : List V) (t : Vector ℕ m) :
    read a (stamp a b l t) = number (read a t) b l := by
  induction l generalizing b t with
  | nil => rfl
  | cons x l ih => rw [stamp,ih,read_set,number_cons]

theorem start_eq (c : Config V) :
    desk a (start a c) (startGroups a) = Desk.start c := by
  simp only [desk,start,Desk.start,write_eq,stamp_eq,startGroups_eq,read_init,mark,(Queues.start_eq _).1]

end UMP.UnitSearch.Direct
