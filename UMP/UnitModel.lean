import UMP.Problem
import UMP.UnitOneRun
import UMP.UnitSecondRun
import UMP.CostRectArray
import UMP.UnitIteration
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform, total pseudocode with scalar costs

The input dimensions are available at run time. There is no constructor for
quoting an arbitrary function, charging an arbitrary amount or consulting a
predicate on a whole array. Products pass values or references. External arrays are
immutable. A local buffer pays for initialization and every single edit. The interpreter
has no fuel parameter. Search short-circuits, and iteration is bounded by a
previously computed index. The only sources of indices are dimensions, zero,
loop counters, predecessor, successor, selection, and arithmetic bounded by existing indices.
-/

namespace UMP.UnitCost

/-- A loop bound is exclusive. A failed search returns this bound. -/
def seek (p : ℕ → Bool × ℕ) (stop : ℕ) : List ℕ → ℕ × ℕ
  | [] => (stop,1)
  | i :: is =>
    let b := p i
    if b.1 then (i,b.2+2)
    else
      let z := seek p stop is
      (z.1, b.2+3+z.2)

/-- Loop control includes initialization and the final guard, and two
operations (guard, increment) per visited index. -/
def iterate {S : Type} (p : ℕ → S → S × ℕ) : List ℕ → S → S × ℕ
  | [], s => (s,1)
  | i :: is, s =>
    let a := p i s
    let z := iterate p is a.1
    (z.1,a.2+2+z.2)

/-- A control step returns its next state and an early-exit flag.
The last failed guard, and every continuing increment, are charged. -/
def stopping {S : Type} (p : ℕ → S → (S × Bool) × ℕ) : List ℕ → S → S × ℕ
  | [], s => (s,1)
  | i :: is, s =>
    let a := p i s
    if a.1.2 then (a.1.1,a.2+2)
    else
      let z := stopping p is a.1.1
      (z.1,a.2+3+z.2)

/-- Only scalar values or fixed products of them can escape an iteration
in the control state or through a single write. No buffer references. -/
inductive Plain (F : Type) : Type → Type 1 where
  | field : Plain F F
  | index : Plain F ℕ
  | flag : Plain F Bool
  | nil : Plain F Unit
  | pair {X Y} : Plain F X → Plain F Y → Plain F (X × Y)

/-- An arbitrary finite tuple of private arrays. Each loop body observes
one snapshot and emits one indexed change per array. An out-of-range
destination skips that change. The interpreter charges the guard and the
write in either case. -/
inductive Local (F : Type) : Type → Type → Type 1 where
  | array {Y} : Plain F Y → Local F (Array Y) (ℕ × Y)
  | bundle {A B C D} : Local F A B → Local F C D → Local F (A × C) (B × D)

def Local.copy {F} : {A D : Type} → Local F A D → A → A × ℕ
  | _, _, .array _, a => (Array.ofFn (fun i : Fin a.size => a[i]), 3+4*a.size)
  | _, _, .bundle b c, a =>
    let u := b.copy a.1
    let v := c.copy a.2
    ((u.1,v.1),u.2+v.2+3)

def Local.put {F} : {A D : Type} → Local F A D → A → D → A × ℕ
  | _, _, .array _, a, d => (a.setIfInBounds d.1 d.2,4)
  | _, _, .bundle b c, a, d =>
    let u := b.put a.1 d.1
    let v := c.put a.2 d.2
    ((u.1,v.1),u.2+v.2+5)

def Local.step {F A D S} (b : Local F A D)
    (body : ℕ → S × A → ((S × Bool) × D) × ℕ)
    (i : ℕ) (w : S × A) : ((S × A) × Bool) × ℕ :=
  let z := body i w
  let a := b.put w.2 z.1.2
  (((z.1.1.1,a.1),z.1.1.2),z.2+a.2+6)

/-- Materialize the whole table. The sum denotes the work of the same
family of cell evaluations, including control and a write for each cell. -/
def build {Y : Type} (m : ℕ) (f : ℕ → Y × ℕ) : Array Y × ℕ :=
  (Array.ofFn (fun i : Fin m => (f i.val).1),
    2 + ∑ i ∈ Finset.range m, ((f i).2+3))

/-- First-order pseudocode. Intermediate types are indices, never a supply
of implicit operations on their inhabitants. -/
inductive Code (F : Type) [Field F] : Type → Type → Type 1 where
  | arg {X} : Code F X X
  | fst {X Y} : Code F (X × Y) X
  | snd {X Y} : Code F (X × Y) Y
  | both {X Y Z} : Code F X Y → Code F X Z → Code F X (Y × Z)
  | pipe {X Y Z} : Code F X Y → Code F Y Z → Code F X Z
  | branch {X Y} : Code F X Bool → Code F X Y → Code F X Y → Code F X Y
  | bit {X} : Bool → Code F X Bool
  | flip : Code F Bool Bool
  | scalar {X} : F → Code F X F
  | add : Code F (F × F) F
  | sub : Code F (F × F) F
  | mul : Code F (F × F) F
  | div : Code F (F × F) F
  | isZero : Code F F Bool
  | zero {X} : Code F X ℕ
  | rows {X} : Code F X ℕ
  | pairs {X} : Code F X ℕ
  | inc : Code F ℕ ℕ
  | dec : Code F ℕ ℕ
  | lt : Code F (ℕ × ℕ) Bool
  | eq : Code F (ℕ × ℕ) Bool
  | plusTo : Code F (ℕ × ℕ × ℕ) ℕ
  | timesTo : Code F (ℕ × ℕ × ℕ) ℕ
  | minus : Code F (ℕ × ℕ) ℕ
  | quotient : Code F (ℕ × ℕ) ℕ
  | remainder : Code F (ℕ × ℕ) ℕ
  | size {Y} : Code F (Array Y) ℕ
  | edits {X Y} : Code F X ℕ → Code F (X × ℕ) Y → Code F X ℕ →
      Code F ((X × ℕ) × Array Y) (ℕ × Y) → Code F X (Array Y)
  /-- Expanded by the scalar tensor routines, including input and output.
  The coefficient table is part of the fixed syntax. -/
  | rect {q k} : Rect.Seed F q k → 2 ≤ q →
      Code F ((ℕ × ℕ × ℕ) × Array (Array F) × Array (Array F)) (Array (Array F))
  | entry : Code F ((ℕ × ℕ) × Bool) F
  | read {Y} : Code F ((Array Y × ℕ) × Y) Y
  | find {X} : Code F X ℕ → Code F (X × ℕ) Bool → Code F X ℕ
  | tab {X Y} : Code F X ℕ → Code F (X × ℕ) Y → Code F X (Array Y)
  | untilStop {X S} : Code F X ℕ → Code F X S →
      Code F ((X × ℕ) × S) (S × Bool) → Code F X S
  | drive {X S A D} : Plain F S → Local F A D → Code F X ℕ → Code F X S →
      Code F X A → Code F ((X × ℕ) × S × A) ((S × Bool) × D) → Code F X (S × A)
  | fold {X S} : Code F X ℕ → Code F X S → Code F ((X × ℕ) × S) S → Code F X S

  /-- Closed subroutine expansion, with no functional or cost parameter.
  Uses the very same scalar tensor implementation as rect. -/
  | firstPhase {q k} : Rect.Seed F q k → 2 ≤ q → Code F Unit (UnitFirst.Encoded F)

  /-- Decode one stored dictionary, perform the indexed length-three
  sweep, restore the new dictionary, and write both masks. -/
  | secondPhase {q k} : Rect.Seed F q k → 2 ≤ q →
      Code F (UnitFirst.Encoded F) (UnitFirst.Encoded F)

  /-- Run a single phase on the four arrays. The Boolean selects a
  one-path search or a blocking phase. The flag returned with the new
  dictionary signals termination of the one-path loop. The cost includes
  decoding and encoding, and all work internal to the chosen phase. -/
  | nextPhase {q k} : Rect.Seed F q k → 2 ≤ q →
      Code F ((Bool × ℕ) × UnitFirst.Encoded F) (UnitFirst.Encoded F × Bool)

  /-- Rebind the input for a subexpression by copying m indexed pairs.
  The indices are supplied in an ordinary array and need not be distinct.
  A missing or invalid index produces a pair of zero columns. The scalar
  tabulation and its exact cost are verified in UnitReindex. -/
  | onPairs {X Y} : Code F X Y → Code F ((ℕ × Array ℕ) × X) Y

variable {F X Y : Type} [Field F] [DecidableEq F] {r n : ℕ}

def cell (A : PairMatrix F r n) (i j : ℕ) (b : Bool) : F :=
  if h : i < r then
    if k : j < n then A ⟨i,h⟩ (⟨j,k⟩,b) else 0
  else 0

/-- Two guarded entries for a row of one indexed pair. -/
def fetchPair (A : PairMatrix F r n) (ix : Array ℕ) (j i : ℕ) :=
  let k := ix[j]?.getD n
  (cell A i k false, cell A i k true)

/-- Materialize the restricted input before invoking the subexpression.
The array is in pair-major order. -/
def gatherPairs (A : PairMatrix F r n) (m : ℕ) (ix : Array ℕ) :=
  Vector.ofFn fun j : Fin m => Vector.ofFn fun i : Fin r => fetchPair A ix j i

@[macro_inline] def indexed (A : PairMatrix F r n) (m : ℕ) (ix : Array ℕ) :
    PairMatrix F r m :=
  let t := gatherPairs A m ix
  Matrix.of fun i p =>
    let a := (t.get p.1).get i
    if p.2 then a.2 else a.1

def copyFee (m r : ℕ) := 3 + m * (6 + 35*r)

/-- The additive constants charge the primitive itself, the formation of a
pair or binding, or a control test. A guarded load pays the tests as well.
There is no evaluation of the unselected branch. -/
def Code.run {r n : ℕ} (A : PairMatrix F r n) : {X Y : Type} → Code F X Y → X → Y × ℕ
  | _, _, .arg, x => (x,1)
  | _, _, .fst, x => (x.1,1)
  | _, _, .snd, x => (x.2,1)
  | _, _, .both p q, x =>
    let a := run A p x
    let b := run A q x
    ((a.1,b.1),a.2+b.2+1)
  | _, _, .pipe p q, x =>
    let a := run A p x
    let b := run A q a.1
    (b.1,a.2+b.2+1)
  | _, _, .branch p y z, x =>
    let a := run A p x
    let b := if a.1 then run A y x else run A z x
    (b.1,a.2+b.2+1)
  | _, _, .bit b, _ => (b,1)
  | _, _, .flip, x => (!x,1)
  | _, _, .scalar a, _ => (a,1)
  | _, _, .add, x => (x.1+x.2,1)
  | _, _, .sub, x => (x.1-x.2,1)
  | _, _, .mul, x => (x.1*x.2,1)
  | _, _, .div, x => (x.1/x.2,1)
  | _, _, .isZero, x => (decide (x = 0),1)
  | _, _, .zero, _ => (0,1)
  | _, _, .rows, _ => (r,1)
  | _, _, .pairs, _ => (n,1)
  | _, _, .inc, x => (x+1,1)
  | _, _, .dec, x => (x-1,1)
  | _, _, .lt, x => (decide (x.1 < x.2),1)
  | _, _, .eq, x => (decide (x.1 = x.2),1)
  | _, _, .plusTo, x => (min x.1 (x.2.1+x.2.2),2)
  | _, _, .timesTo, x => (min x.1 (x.2.1*x.2.2),2)
  | _, _, .minus, x => (x.1-x.2,1)
  | _, _, .quotient, x => (x.1/x.2,1)
  | _, _, .remainder, x => (x.1%x.2,1)
  | _, _, .size, x => (x.size,1)
  | _, _, .edits m initial count step, x =>
    let a := run A m x
    let b := build a.1 (fun i => run A initial (x,i))
    let t := run A count x
    let z := iterate (fun i s =>
      let e := run A step ((x,i),s)
      (s.setIfInBounds e.1.1 e.1.2,e.2+2)) (List.range t.1) b.1
    (z.1, a.2+b.2+t.2+1+z.2)
  | _, _, .rect R hq, x => Rect.Scalar.Tile.arrayProduct R hq x
  | _, _, .entry, x => (cell A x.1.1 x.1.2 x.2,3)
  | _, _, .read, x => (x.1.1[x.1.2]?.getD x.2,2)
  | _, _, .find m p, x =>
    let a := run A m x
    let z := seek (fun i => run A p (x,i)) a.1 (List.range a.1)
    (z.1,a.2+1+z.2)
  | _, _, .tab m p, x =>
    let a := run A m x
    let z := build a.1 (fun i => run A p (x,i))
    (z.1,a.2+z.2)
  | _, _, .untilStop m init p, x =>
    let a := run A m x
    let b := run A init x
    let z := stopping (fun i s => run A p ((x,i),s)) (List.range a.1) b.1
    (z.1,a.2+b.2+1+z.2)
  | _, _, .drive _ l m init tables p, x =>
    let a := run A m x
    let b := run A init x
    let c := run A tables x
    let d := l.copy c.1
    let z := stopping (l.step (fun i s => run A p ((x,i),s))) (List.range a.1) (b.1,d.1)
    (z.1,a.2+b.2+c.2+d.2+2+z.2)
  | _, _, .fold m init p, x =>
    let a := run A m x
    let b := run A init x
    let z := iterate (fun i s => run A p ((x,i),s)) (List.range a.1) b.1
    (z.1,a.2+b.2+1+z.2)

  | _, _, .firstPhase R hq, _ => UnitOne.run R hq A

  | _, _, .secondPhase R hq, x => UnitSecond.run R hq r n x

  | _, _, .nextPhase R hq, x => UnitIteration.run R hq r n x

  | _, _, .onPairs p, x =>
    let z := run (indexed A x.1.1 x.1.2) p x.2
    (z.1,copyFee x.1.1 r + z.2 + 4)

open Rect.Scalar.Tile in
/-- One expression for all sizes. Both copies of the input rectangles, the
padding, recursive evaluation, summation and output writes are included. -/
theorem rect_uniform (F : Type) [Field F] [DecidableEq F] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p : Code F ((ℕ × ℕ × ℕ) × Array (Array F) × Array (Array F)) (Array (Array F)))
      (C : ℝ), 0 < C ∧
      ∀ a b c r n : ℕ, 0 < a → 0 < b → b^2 ≤ r →
        ∀ (A : PairMatrix F r n) (X Y : Array (Array F)),
          let z := p.run A ((a,b,c),X,Y)
          z.1 = toRows (arrayGrid a b X * arrayGrid b c Y) ∧
            (z.2:ℝ) ≤ C * (r:ℝ)^δ * Cost.shape a c ((b:ℝ)^2) := by
  obtain ⟨q,k,hq,R,C,hC,h⟩ := array_uniform F hδ
  exact ⟨.rect R hq,C,hC,fun a b c r _ ha hb hr _ X Y => h a b c r ha hb hr X Y⟩

abbrev Program (F : Type) [Field F] := Code F Unit (Array Bool)

/-- Mathematical interpretation of the output bits. No conversion to a
list of selected labels is required of the algorithm. -/
def selected (n : ℕ) (bits : Array Bool) : Selection n :=
  Finset.univ.filter fun j : Fin n => bits[j.val]? = some true

def Solves (p : Program F) (A : PairMatrix F r n) (K ε : ℝ) : Prop :=
  let z := p.run A ()
  z.1.size = n ∧ Optimal A (selected n z.1) ∧
    (z.2 : ℝ) ≤ K * (↑(2*n) : ℝ) * (r : ℝ)^((3 : ℝ)/2 + ε)

/-- One finite expression for all dimensions and all admissible inputs. -/
def Target : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ε : ℝ), 0 < ε →
  ∃ (p : Program F) (K : ℝ), 0 < K ∧
    ∀ (r n : ℕ) (A : PairMatrix F r n), Admissible A → Solves p A K ε

end UMP.UnitCost
