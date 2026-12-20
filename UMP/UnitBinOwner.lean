import UMP.UnitBinPage
import UMP.UnitLaunch

/-!
# The scalar program computing a page destination

The directory consists of the pointer and title arrays maintained
by the smaller-side moves. The last bit array says which names have
a birth time. These are references to existing desk columns.
-/
namespace UMP.UnitCost.Bins
open UnitSearch HI.PhaseLink HI.PhaseLink.Reduced
variable {F : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    (M : PairMatrix F r n)

abbrev Columns := Array ℕ × Array ℕ × Array Bool
abbrev Request := Columns × ℕ
abbrev Test := Request × ℕ

def title : Code F Request ℕ :=
  let i : Code F Request ℕ := .pipe (.both (.both (.pipe .fst .fst) .snd) .zero) .read
  .pipe (.both (.both (.pipe (.pipe .fst .snd) .fst) i) .zero) .read

def check : Code F Test ℕ :=
  let d : Code F Test Columns := .pipe .fst .fst
  let fixed : Code F Test Bool := .pipe (.both (.pipe .fst .snd) .snd) .eq
  let next : Code F Test ℕ := .pipe (.both d .snd) title
  let valid : Code F Test Bool := .pipe (.both next .snd) .eq
  let mask : Code F Test (Array Bool) := .pipe (.pipe d .snd) .snd
  let born : Code F Test Bool := .pipe (.both (.both mask .snd) (.bit false)) .read
  let stop : Code F Test ℕ := .pipe (.pipe d .fst) .size
  .branch fixed stop (.branch valid (.branch born .snd stop) stop)

def destination : Code F Request ℕ := .pipe (.both .arg title) check

def name (a : Columns) (x : ℕ) :=
  a.2.1[a.1[x]?.getD 0]?.getD 0

def value (a : Columns) (x : ℕ) :=
  let b := name a x
  if x = b then a.1.size
  else if name a b = b then
    if a.2.2[b]?.getD false then b else a.1.size
  else a.1.size

theorem destination_spec (a : Columns) (x : ℕ) :
    let z := destination.run M (a,x)
    z.1 = value a x ∧ z.2 ≤ 86 := by
  have lookup (y : ℕ) : title.run M (a,y) = (name a y,21) := rfl
  simp only [destination,check,Code.run,lookup,value]
  generalize name a x = y
  generalize name a y = z
  by_cases e : x = y <;> by_cases f : z = y <;>
    by_cases b : a.2.2[y]?.getD false = true <;> simp [e,f,b]

abbrev Site (n r N : ℕ) := Node n r N

def cells {X : Type} (f : Site n r N → X) :=
  Array.ofFn fun i : Fin (width n r N) => f (atID n r N i)

theorem get_cell {X : Type} (f : Site n r N → X) (x : Site n r N) :
    (cells f)[wallID x]? = some (f x) := by
  have e : atID n r N ⟨wallID x,wallID_lt x⟩ = x := wallID_inj (atID_eq _)
  simp [cells,show wallID x < width n r N from wallID_lt x,e]

def columns (d : Desk (Site n r N)) : Columns :=
  (cells (wallID ∘ d.dir.ptr),cells (wallID ∘ d.dir.title),cells fun i => (d.born i).isSome)

theorem name_eq (d : Desk (Site n r N)) (x : Site n r N) :
    name (columns d) (wallID x) = wallID (d.dir.name x) := by
  simp [name,columns,get_cell,UnitClasses.Dir.name]

theorem value_eq (d : Desk (Site n r N)) (x : Site n r N) :
    value (columns d) (wallID x) =
      ((bidder d x).map wallID).getD (width n r N) := by
  have size : (columns d).1.size = width n r N := by simp [columns,cells]
  have birth (y : Site n r N) :
      (columns d).2.2[wallID y]? = some (d.born y).isSome := get_cell _ _
  simp only [value,name_eq,wallID_inj.eq_iff,bidder,current,bne_iff_ne,
    Bool.and_eq_true,beq_iff_eq,birth,size,Option.getD_some]
  generalize d.dir.name x = y
  generalize d.dir.name y = z
  by_cases e : x = y <;> by_cases f : z = y <;>
    by_cases b : (d.born y).isSome = true <;> simp [e,f,b]

end UMP.UnitCost.Bins
