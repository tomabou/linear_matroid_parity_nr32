import UMP.UnitModel

/-!
# Two-array implementation of checked scratch

The first array assigns physical addresses to packed positions. Only the
prefix of the second array is valid. A read first checks the position,
then the key. Neither array has to be cleared before reuse. A write may
overwrite the old address and unconditionally extends the valid prefix.
The read program and the simultaneous edit are built from elementary
instructions. The two arrays may contain arbitrary old values on entry.
-/
namespace UMP.UnitCost.Sparse
open UnitSearch
variable {F X K : Type} [Field F] [DecidableEq F] {n r : ℕ} (A : PairMatrix F r n)

abbrev Buffers (X : Type) := Array ℕ × Array (ℕ × X)
abbrev Input (X : Type) := ((ℕ × X) × ℕ) × Buffers X
abbrev Args (X : Type) := (ℕ × X) × ℕ × Array (ℕ × X)
abbrev Checked (X : Type) := Args X × ℕ

def index : Code F (Input X) ℕ :=
  .pipe (.both (.both (.pipe .snd .fst) (.pipe (.pipe .fst .fst) .fst)) .zero) .read

def check : Code F ((ℕ × X) × ℕ × X) X :=
  .branch (.pipe (.both (.pipe .fst .fst) (.pipe .snd .fst)) .eq)
    (.pipe .snd .snd) (.pipe .fst .snd)

def guarded : Code F (Checked X) X :=
  let k : Code F (Checked X) (ℕ × X) := .pipe .fst .fst
  let p : Code F (Checked X) (ℕ × Array (ℕ × X)) := .pipe .fst .snd
  let valid := Code.pipe (.both .snd (.pipe p .fst)) .lt
  let v := Code.pipe (.both (.both (.pipe p .snd) .snd) k) .read
  .branch valid (.pipe (.both k v) check) (.pipe k .snd)

def read : Code F (Input X) X :=
  let params : Code F (Input X) (Args X) :=
    .both (.pipe .fst .fst) (.both (.pipe .fst .snd) (.pipe .snd .snd))
  .pipe (.both params index) guarded

def value (b : Buffers X) (i len : ℕ) (d : X) :=
  let p := b.1[i]?.getD 0
  if p < len then
    let z := b.2[p]?.getD (i,d)
    if i = z.1 then z.2 else d
  else d

theorem check_run (x y : ℕ × X) :
    check.run A (x,y) = (if x.1 = y.1 then y.2 else x.2,13) := by
  by_cases e : x.1 = y.1 <;> simp [check,Code.run,e]

theorem read_run (b : Buffers X) (i len : ℕ) (d : X) :
    let z := read.run A (((i,d),len),b)
    z.1 = value b i len d ∧ z.2 ≤ 80 := by
  by_cases e : b.1[i]?.getD 0 < len <;>
    simp [read,guarded,index,Code.run,check_run,value,e]

abbrev Edits (X : Type) := (ℕ × ℕ) × ℕ × ℕ × X
abbrev Control (X : Type) := (ℕ × X) × ℕ

def cells (p : Plain F X) : Local F (Buffers X) (Edits X) :=
  .bundle (.array .index) (.array (.pair .index p))

def instructions : Code F (Control X) ((Control X × Bool) × Edits X) :=
  .both (.both (.both .fst (.pipe .snd .inc)) (.bit false))
    (.both (.both (.pipe .fst .fst) .snd) (.both .snd .fst))

def body : Code F ((Unit × ℕ) × Control X × Buffers X) ((Control X × Bool) × Edits X) :=
  .pipe (.pipe .snd .fst) instructions

def put (b : Buffers X) (i len : ℕ) (x : X) : Buffers X :=
  (b.1.setIfInBounds i len,b.2.setIfInBounds len (i,x))

theorem put_run (p : Plain F X) (b : Buffers X) (i len step : ℕ) (x : X) :
    let z := (cells p).step (fun j w => body.run A (((),j),w)) step (((i,x),len),b)
    z.1 = ((((i,x),len+1),put b i len x),false) ∧ z.2 ≤ 80 := by
  simp [Local.step,cells,Local.put,put,body,instructions,Code.run]

end UMP.UnitCost.Sparse
