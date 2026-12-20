import UMP.UnitGroupData

/-! # Stage each incoming trail once before overwriting the old columns -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}


open HI HI.Config
variable (a : Axis V m)

def batch : List (V × X) → Vector X m → Vector X m
  | [],r => r
  | (i,x)::l,r => batch l (setAt a r i x)

def jobs (f : V → X) (l : List V) := l.map fun x => (x,f x)

def applyJobs (u : Data V m) (l active : List V) (xs : List (V × Trail V)) : Data V m :=
  let t := batch a xs u.word
  {u with
    lit := write a (fun _ => true) l u.lit
    word := t
    age := stamp a u.time l u.age
    time := u.time + l.length
    queue := (Queues.emit (fun z => (read a t z).level) active u.queue).1}

def prepare (u : Data V m) (x y z : V) :=
  {u with seen := write a (fun _ => true) [y,z] u.seen, par := setAt a u.par y x}

def pivot (u : Data V m) (d : Step2 V) : Data V m :=
  let t := read a u.word d.c
  {u with
    seen := write a (fun _ => true) [d.bud,d.tip] u.seen
    lit := setAt a u.lit d.tip true
    dead := setAt a u.dead d.g true
    par := setAt a u.par d.bud d.c
    word := setAt a u.word d.tip t
    time := u.time+1
    used := u.used+1}

def record (u : Data V m) (b : V) (k : ℕ) :=
  {u with born := setAt a u.born b (some k)}

variable [DecidableEq V] (u : Data V m) (g : Groups V m)

theorem batch_eq (f : V → X) (l : List V) (t : Vector X m) :
    read a (batch a (jobs f l) t) = put (read a t) f l := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih =>
    change read a (batch a (jobs f l) (setAt a t x (f x))) = _
    rw [ih,read_set,put_cons]

theorem applyJobs_eq (l active : List V) (f : V → Trail V) :
    desk a (applyJobs a u l active (jobs f l)) g = (desk a u g).assign l active f := by
  simp only [desk,applyJobs,Desk.assign,write_eq,batch_eq,stamp_eq,Queues.emit_eq]

theorem prepare_eq (x y z : V) :
    desk a (prepare a u x y z) g = (desk a u g).prepare x y z := by
  simp only [desk,prepare,Desk.prepare,write_eq,read_set]

theorem pivot_eq (d : Step2 V) :
    desk a (pivot a u d) g = (desk a u g).pivot d := by
  simp only [desk,pivot,Desk.pivot,write_eq,read_set]

theorem record_eq (b : V) (k : ℕ) :
    desk a (record a u b k) g = (desk a u g).record b k := by
  simp only [desk,record,Desk.record,read_set]

end UMP.UnitSearch.Direct
