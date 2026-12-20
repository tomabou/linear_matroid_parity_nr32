import UMP.UnitPlanner

/-! # Adjacency and state at scalar addresses -/
namespace UMP.UnitPlanner.ArrayPass
open Shell.TreeBasis Shell.TreeBasis.Planner
variable {W X F : Type} {v : ℕ} (addr : W → Fin v)


/-- Packed bit arrays and two output lists. -/
structure Frame (W X : Type) (v : ℕ) where
  es : List (W × W)
  rows : List (Pick W X)
  fixed : Vector Bool v
  free : Vector Bool v

def view (r : Frame W X v) : UnitPlanner.Store W X :=
  ⟨r.es,r.rows,r.fixed.get ∘ addr,r.free.get ∘ addr⟩

def put {α : Type} (d : Vector α v) (i : W) (x : α) :=
  d.set (addr i).val x (addr i).isLt

def test (r : Frame W X v) (first : Bool) (i : W) :=
  r.fixed.get (addr i) || (!first && r.free.get (addr i))

def step (r : Frame W X v) (first : Bool) (z : Pick W X) : Frame W X v :=
  let es := (z.src,z.dst)::r.es
  let rows := z::r.rows
  if first then ⟨es,rows,put addr r.fixed z.dst true,r.free⟩
  else ⟨es,rows,r.fixed,put addr r.free z.dst true⟩

def beginAt (r : Frame W X v) (i : W) :=
  { r with free := put addr r.free i true }

def link (r : Frame W X v) (p : Pick W X) (x : X) : Frame W X v :=
  ⟨(p.src,p.dst)::r.es,⟨p.src,p.dst,x⟩::p::r.rows,
    put addr (put addr r.fixed p.dst true) p.src true,r.free⟩

abbrev Table (W X : Type) (v : ℕ) := Vector (List (Pick W X)) v

def index : List (Pick W X) → Table W X v
  | [] => Vector.ofFn (fun _ => [])
  | z::l =>
    let d := index l
    put addr d z.src (z::d.get (addr z.src))

variable [DecidableEq W] (inj : Function.Injective addr)
include inj

theorem put_eq {α : Type} (d : Vector α v) (i : W) (x : α) :
    (put addr d i x).get ∘ addr = Function.update (d.get ∘ addr) i x := by
  funext j
  change (put addr d i x)[(addr j).val] = _
  simp only [put,Vector.getElem_set,Fin.val_inj,inj.eq_iff,Function.update_apply]
  by_cases e : i = j
  · subst j; simp
  simp only [e,Ne.symm e,ite_false]; rfl

theorem step_eq (r : Frame W X v) (b : Bool) (z : Pick W X) :
    view addr (step addr r b z) = (view addr r).step b z := by
  cases b <;> simp only [step,view,UnitPlanner.Store.step,Bool.false_eq_true,ite_true,
    ite_false,put_eq addr inj]

theorem begin_eq (r : Frame W X v) (i : W) :
    view addr (beginAt addr r i) = (view addr r).begin i := by
  simp only [view,beginAt,UnitPlanner.Store.begin,put_eq addr inj]

theorem link_eq (r : Frame W X v) (p : Pick W X) (x : X) :
    view addr (link addr r p x) = (view addr r).link p x := by
  simp only [view,link,UnitPlanner.Store.link,put_eq addr inj]

theorem index_eq (l : List (Pick W X)) :
    (index addr l).get ∘ addr = UnitPlanner.index l := by
  induction l with
  | nil =>
    funext i
    change (Vector.ofFn (fun _ : Fin v => ([] : List (Pick W X))))[(addr i).val] = []
    simp
  | cons z l ih =>
    rw [index,UnitPlanner.index,put_eq addr inj,ih]
    rw [← ih]
    rfl

end UMP.UnitPlanner.ArrayPass
