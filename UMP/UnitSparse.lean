import UMP.CostHICells

/-!
# Direct-address scratch and staged numerical writes

An address word in the scratch region may initially contain *anything*.
Validate it first against the length of a packed log, then against the
key stored at that position. Only then can its payload be used. Both
tests are charged. No payload in an unwritten slot is consulted. This
avoids a quadratic clearing pass without any assumption of fresh zeros.

All components of a slot are scalars at the point of use. A commit
writes the slot, the pointer and the length, including for repeat edits.
The same argument also works with a region reused after an earlier call.
-/

namespace UMP.UnitSearch
open HI HI.Reverse HI.Reverse.Heads

structure Scratch (K X : Type) where
  addr : K → ℕ
  data : ℕ → Option (K × X)
  size : ℕ

namespace Scratch
variable {K X : Type} [DecidableEq K]

def empty (a : K → ℕ) (b : ℕ → Option (K × X)) : Scratch K X := ⟨a,b,0⟩

def get (s : Scratch K X) (fallback : K → X) (x : K) :=
  let i := s.addr x
  if i < s.size then
    match s.data i with
    | some (z,u) => if x = z then u else fallback x
    | none => fallback x
  else fallback x

def write (s : Scratch K X) (x : K) (u : X) : Scratch K X :=
  ⟨Function.update s.addr x s.size,Function.update s.data s.size (some (x,u)),s.size+1⟩

theorem empty_get (a : K → ℕ) (b : ℕ → Option (K × X)) (f : K → X) :
    (empty a b).get f = f := by funext x; simp [get,empty]

theorem write_get (s : Scratch K X) (f : K → X) (x : K) (u : X) :
    (s.write x u).get f = Function.update (s.get f) x u := by
  funext y
  by_cases eq : y = x
  · subst y; simp [write,get]
  by_cases h : s.addr y = s.size
  · simp [write,get,eq,h]
  have e : s.addr y < s.size+1 ↔ s.addr y < s.size := by omega
  simp [write,get,eq,h,e]

/-- The count is in units of the six basic actions in Cells.store.
The multiplier in applyAct also pays all address and validation steps. -/
def batch (s : Scratch K X) : List (K × X) → Scratch K X × ℕ
  | [] => (s,1)
  | (x,u)::l =>
    let z := (s.write x u).batch l
    (z.1,z.2+6)

theorem batch_get (s : Scratch K X) (f : K → X) (l : List (K × X)) :
    (s.batch l).1.get f = l.foldl (fun g e => Function.update g e.1 e.2) (s.get f) ∧
    (s.batch l).2 = 6*l.length+1 := by
  induction l generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons e l ih =>
    obtain ⟨x,u⟩ := e
    obtain ⟨eq,w⟩ := ih (s.write x u)
    simp only [batch,eq,w,write_get,List.foldl_cons,List.length_cons]
    exact ⟨True.intro,by omega⟩

end Scratch

structure Grid (V F : Type) where
  base : V → V → F
  cells : Scratch (V × V) F

namespace Grid
variable {V F : Type} [DecidableEq V]

/-- Canonical representative for untouched scratch. -/
def start (f : V → V → F) : Grid V F :=
  ⟨f,Scratch.empty (fun _ => 0) (fun _ => none)⟩

def view (A : Grid V F) (x y : V) := A.cells.get (Function.uncurry A.base) (x,y)

theorem start_view (f : V → V → F) : (start f).view = f := by
  funext x y
  simp only [view,start,Scratch.empty_get,Function.uncurry_apply_pair]

variable [Field F] [DecidableEq F]

def kernel (A : Grid V F) (d : Step2 V) (b : V) (back : Bool) (xs : List V) :=
  let ps := Cells.targets d b (d.tip :: xs)
  let vals := Cells.stage A.view d back ps.1
  let z := A.cells.batch vals.1
  ({A with cells := z.1},ps.2+vals.2+z.2)

theorem kernel_eq (A : Grid V F) (d : Step2 V) (b : V) (back : Bool) (xs : List V) :
    (A.kernel d b back xs).1.view = (Cells.kernel A.view d b back xs).1 ∧
    (A.kernel d b back xs).2 = (Cells.kernel A.view d b back xs).2 := by
  let edits := (Cells.stage A.view d back (Cells.targets d b (d.tip::xs)).1).1
  obtain ⟨m,w⟩ := Cells.store_spec (Function.uncurry A.view) edits
  obtain ⟨e,p⟩ := A.cells.batch_get (Function.uncurry A.base) edits
  unfold edits at m w e p
  dsimp only [kernel,Cells.kernel]
  rw [m,w,p]
  refine ⟨?_,rfl⟩
  funext x y
  exact congrFun e (x,y)

def forward (A : Grid V F) (d : Step2 V) (b : V) (lane : List V) :=
  let xs := Cells.scan A.view d lane
  let z := A.kernel d b false xs.1
  (z.1,xs.2+z.2)

theorem forward_eq (A : Grid V F) (d : Step2 V) (b : V) (lane : List V) :
    (A.forward d b lane).1.view = (Cells.applyForward A.view d b lane).1 ∧
    (A.forward d b lane).2 = (Cells.applyForward A.view d b lane).2 := by
  obtain ⟨e,p⟩ := A.kernel_eq d b false (Cells.scan A.view d lane).1
  exact ⟨e,congrArg ((Cells.scan A.view d lane).2 + ·) p⟩

end Grid
end UMP.UnitSearch
