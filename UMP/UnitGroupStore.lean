import UMP.UnitClasses

/-! # Representing all four class tables by indexed vectors -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}


structure Axis (V : Type) (m : ℕ) where
  id : V → Fin m
  item : Fin m → V
  back : Function.LeftInverse item id

structure Groups (V : Type) (m : ℕ) where
  ptr : Vector V m
  title : Vector V m
  bag : Vector (List V) m
  size : Vector ℕ m

variable (a : Axis V m)

def read (d : Vector X m) := UnitClasses.view a.id d

def setAt (d : Vector X m) (i : V) (x : X) :=
  d.set (a.id i).val x

def init (f : V → X) := Vector.ofFn (f ∘ a.item)

theorem read_init (f : V → X) : read a (init a f) = f := by
  funext x
  simp only [read,UnitClasses.view,init,Vector.getElem_ofFn,Function.comp_apply,Fin.eta,a.back x]

theorem read_set [DecidableEq V] (d : Vector X m) (i : V) (x : X) :
    read a (setAt a d i x) = Function.update (read a d) i x :=
  UnitClasses.store _ a.back.injective _ _ _

def directory (d : Groups V m) : Dir V :=
  ⟨read a d.ptr,read a d.title,read a d.bag,read a d.size⟩

def startGroups : Groups V m :=
  ⟨init a id,init a id,init a (fun x => [x]),init a (fun _ => 1)⟩

theorem startGroups_eq : directory a (startGroups a) = UnitClasses.init V := by
  simp only [directory,startGroups,read_init,UnitClasses.init]

def name (d : Groups V m) (i : V) := read a d.title (read a d.ptr i)

/-- Follow the smaller chain once for pointer writes and once for
concatenation. The surviving title is the old first title in either
orientation. No reference to the old arrays is stored in a cell. -/
def move (d : Groups V m) (i j b : V) : Groups V m :=
  let src := read a d.bag j
  let dst := read a d.bag i
  let n := read a d.size j + read a d.size i
  ⟨(UnitClasses.scatter a.id i src d.ptr).1,
    setAt a d.title i b,
    setAt a (setAt a d.bag j []) i (src ++ dst),
    setAt a (setAt a d.size j 0) i n⟩

theorem move_eq [DecidableEq V] (d : Groups V m) (i j b : V) :
    directory a (move a d i j b) = (directory a d).move i j b := by
  have e := (UnitClasses.scatter_spec a.id a.back.injective d.ptr i (read a d.bag j)).1
  simp only [move,directory,Dir.move,read_set]
  rw [read,e]
  rfl

end UMP.UnitSearch.Direct
