import UMP.UnitGroupStore

/-! # Directional coalescence with a physical smaller-to-larger update -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}

variable (a : Axis V m) [DecidableEq V]

def link (d : Groups V m) (x y : V) : Groups V m × ℕ :=
  let i := read a d.ptr x
  let j := read a d.ptr y
  if i = j then (d,5) else
    let l := read a d.size i
    let r := read a d.size j
    let title := read a d.title i
    if l ≤ r then (move a d j i title,24+16*l)
    else (move a d i j title,24+16*r)

def fuse (b : V) : List V → Groups V m → Groups V m × ℕ
  | [],d => (d,1)
  | x::l,d =>
    let u := link a d b x
    let r := fuse b l u.1
    (r.1,u.2+4+r.2)

theorem link_eq (d : Groups V m) (x y : V) :
    Prod.map (directory a) id (link a d x y) = (directory a d).link x y := by
  by_cases same : read a d.ptr x = read a d.ptr y
  · simp [link,Dir.link,directory,same]
  by_cases le : read a d.size (read a d.ptr x) ≤ read a d.size (read a d.ptr y) <;>
    simp only [link,Dir.link,directory,same,le,ite_true,ite_false] <;>
    exact Prod.ext (move_eq a d _ _ _) rfl

theorem fuse_eq (b : V) (l : List V) (d : Groups V m) :
    Prod.map (directory a) id (fuse a b l d) = Dir.fuse b l (directory a d) := by
  induction l generalizing d with
  | nil => rfl
  | cons x l ih =>
    rw [fuse,Dir.fuse,← link_eq]
    simp only [Prod.map_fst,Prod.map_snd,id_eq,← ih]
    rfl

/-- The six instructions per rewritten pointer counted by scatter,
ten per copied list node and the constant header fit exactly. -/
theorem move_bill (d : Groups V m) (ok : (directory a d).Good) (i j : V) :
    let l := read a d.bag j
    23+(UnitClasses.scatter a.id i l d.ptr).2+10*l.length = 24+16*read a d.size j := by
  intro l
  rw [(UnitClasses.scatter_spec _ a.back.injective _ _ _).2]
  have e : read a d.size j = l.length := ok.len j
  omega

theorem fuse_good [Fintype V] (d : Groups V m) (ok : (directory a d).Good)
    (b : V) (l : List V) :
    let z := fuse a b l d
    (directory a z.1).Good ∧
    z.2+16*(directory a d).bank ≤ 1+28*l.length+16*(directory a z.1).bank ∧
    ∀ y, name a z.1 y =
      if ∃ x ∈ l, name a d y = name a d x then name a d b else name a d y := by
  have e := ok.fuse b l
  rw [← fuse_eq] at e
  exact e

end UMP.UnitSearch.Direct
