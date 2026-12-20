import UMP.UnitHIArms
import UMP.UnitModel

/-! # A fixed scalar program for finding the two exits at a fork

The input table stores a block ID, a parent ID and the rank at each
vertex. This is a view of the current state. Constructing and maintaining
that representation is a separate operation. No path lists are traversed.
-/
namespace UMP.UnitCost.HIFork
open HI HI.Config
variable {F V : Type} [Field F] [DecidableEq F] {n r m : ℕ}

abbrev Pair := ℕ × ℕ
abbrev Row := ℕ × ℕ × ℕ
abbrev Input := Array Row × Pair
abbrev Arg := (Input × ℕ) × Pair

private def slot (x : Code F Arg ℕ) : Code F Arg Row :=
  .pipe (.both (.both (.pipe (.pipe .fst .fst) .fst) x)
    (.both .zero (.both .zero .zero))) .read

private def block (x : Code F Arg ℕ) : Code F Arg ℕ :=
  .pipe (slot x) .fst

private def parent (x : Code F Arg ℕ) : Code F Arg ℕ :=
  .pipe (slot (block x)) (.pipe .snd .fst)

private def priority (x : Code F Arg ℕ) : Code F Arg ℕ :=
  .pipe (slot (parent x)) (.pipe .snd .snd)

def step : Code F Arg (Pair × Bool) :=
  let x : Code F Arg ℕ := .pipe .snd .fst
  let y : Code F Arg ℕ := .pipe .snd .snd
  let same : Code F Arg Bool := .pipe (.both (block x) (block y)) (.eq : Code F _ _)
  let below : Code F Arg Bool := .pipe (.both (priority x) (priority y)) (.lt : Code F _ _)
  let root : Code F Arg Bool := .pipe (.both (block (parent x)) (block x)) (.eq : Code F _ _)
  let right : Code F Arg Bool := .branch below (.bit true) root
  .branch same (.both .snd (.bit true))
    (.both (.branch right (.both x (parent y)) (.both (parent x) y)) (.bit false))

/-- One guard per visited block, not one iteration per unit of fuel. -/
def code : Code F Input Pair :=
  .untilStop (.pipe .fst .size) .snd step

def view (e : V ≃ Fin m) (c : Config V) (s : State V F) : Array Row :=
  Array.ofFn fun i =>
    let z := e.symm i
    ((e (s.block z)).val,(e (s.parent z)).val,c.rank s z)

def ids (e : V ≃ Fin m) (x y : V) : Pair := ((e x).val,(e y).val)

variable (A : PairMatrix F r n) (e : V ≃ Fin m) (c : Config V) (s : State V F)

omit [Field F] [DecidableEq F] in
theorem view_get (x : V) :
    ((view e c s)[(e x).val]?).getD (0,0,0) =
      ((e (s.block x)).val,(e (s.parent x)).val,c.rank s x) := by
  simp [view,(e x).isLt]

variable [DecidableEq V]

set_option maxHeartbeats 800000 in
theorem step_spec (j : Pair) (i : ℕ) (x y : V) :
    let z := step.run A (((view e c s,j),i),ids e x y)
    z.1 = (if s.block x = s.block y then (ids e x y,true) else
      (if moveRight c s x y then ids e x (jump s y) else ids e (jump s x) y,false)) ∧
    z.2 ≤ 400 := by
  simp only [step,block,priority,parent,slot,Code.run,ids,view_get,jump,moveRight,floorRank]
  simp only [Fin.val_inj,EmbeddingLike.apply_eq_iff_eq,decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq]
  by_cases low : c.rank s (s.parent (s.block x)) < c.rank s (s.parent (s.block y)) <;>
    simp [low] <;> split_ifs <;> simp_all

/- Exact primitive counts of the three branches, used to deforest
the input view and the proof iterator. No source-table initialization
or representation maintenance is included here. -/
set_option maxHeartbeats 800000 in
theorem step_price (j : Pair) (i : ℕ) (x y : V) :
    (step.run A (((view e c s,j),i),ids e x y)).2 =
      (if s.block x = s.block y then 47 else
        if c.floorRank s x < c.floorRank s y then 211 else 289) := by
  simp only [step,block,priority,parent,slot,Code.run,ids,view_get,floorRank]
  simp only [Fin.val_inj,EmbeddingLike.apply_eq_iff_eq,decide_eq_true_eq]
  by_cases low : c.rank s (s.parent (s.block x)) < c.rank s (s.parent (s.block y)) <;>
    simp [low] <;> split_ifs <;> simp_all

end UMP.UnitCost.HIFork
