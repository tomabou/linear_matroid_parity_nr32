import UMP.UnitDeterministic
import UMP.CostHIMain
import UMP.UnitThreeBase
import UMP.UnitTriApply
import UMP.UnitFront
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic

/-!
# Numerical regression tests

The fixtures and the small direct tensor seed are recovered from version 39.
These are executable checks of concrete answers. They do not provide any
premise, implementation or time bound to the proof library.
-/

namespace UMP.UnitBatch

open Rect Finset

def triple (q : ℕ) : LIdx q × Sq q ≃ Fin (q^2*q*q^2) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

def directSeed (F : Type) [CommRing F] (q : ℕ) : Seed F q (q^2*q*q^2) where
  left t x := if ((triple q).symm t).1 = x then 1 else 0
  right t y := if (((triple q).symm t).1.2,((triple q).symm t).2) = y then 1 else 0
  out t i j := if ((triple q).symm t).1.1 = i ∧ ((triple q).symm t).2 = j then 1 else 0
  law x y i j := by
    rw [← Equiv.sum_comp (triple q), Fintype.sum_prod_type]
    rcases y with ⟨a,b⟩
    simp [ite_and,Prod.mk.injEq]
    rw [sum_eq_single x]
    · simp [eq_comm]
    · intro z _ hz
      simp [hz]
    · simp
end UMP.UnitBatch

namespace Regression
open UMP

def trap (F : Type) [Field F] : PairMatrix F 4 3 :=
  Matrix.of fun i j =>
    let p : ℕ := match j.1.val, j.2 with
      | 0, false => 0 | 0, true => 1
      | 1, false => 0 | 1, true => 2
      | _, false => 1 | _, true => 3
    if i.val = p then 1 else 0

namespace Prepared
open UnitCost

/-- Only the second pair is usable. It leaves singleton 1 in the
middle of two occupied rows, so its inverse map has two sentinel slots. -/
def odd : PairMatrix (ZMod 2) 3 2 :=
  Matrix.of fun i j => if j.1 = 1 ∧ i.val = 2*j.2.toNat then 1 else 0

/-- Evaluate a proven equal state for these tests. Unfolding the scalar
tensor evaluator under the interpreter is slow even for these tiny cases.
The test makes no assertion about elapsed time or the charged cost. -/
def prepared {r n : ℕ} (A : PairMatrix (ZMod 2) r n) (hr : 0 < r) :
    Front.State (ZMod 2) :=
  let p := Virtual.plan (n*2) hr (show 0 < Virtual.rootUp r from Nat.succ_pos _)
  let t := UnitBatch.Dense.finish p (UnitBatch.directSeed (ZMod 2) 2) (by decide) A
  let x := UnitFirst.encode t.chosen t.active t.table
  ((),x,(Positions.compact.run A x.2.1).1)

theorem prepared_eq {r n : ℕ} (A : PairMatrix (ZMod 2) r n) (hr : 0 < r) (hn : 0 < n) :
    ((Front.prepare (UnitBatch.directSeed (ZMod 2) 2) (by decide)).run A ()).1 =
      prepared A hr := by
  let p := Virtual.plan (n*2) hr (show 0 < Virtual.rootUp r from Nat.succ_pos _)
  obtain ⟨_,bound,_⟩ := UnitBatch.budget_exists p (UnitBatch.directSeed (ZMod 2) 2) (by decide)
  have e := (UnitOne.run_spec A hn (UnitOne.flush_bound bound)).1
  simp only [Front.prepare, Code.run, e, prepared]

def exchanged (r n : ℕ) (x : UnitFirst.Encoded (ZMod 2)) :=
  let m := (UnitSecond.decode r n x).1
  let t := Dictionary.Three.Batch.Dense.finish (Stored.unpack m.table)
  (UnitSecond.emit t.table).1

theorem exchanged_eq {r n q k : ℕ} (A : PairMatrix (ZMod 2) r n)
    (R : Rect.Seed (ZMod 2) q k) (hq : 2 ≤ q) (x : UnitFirst.Encoded (ZMod 2)) :
    ((Code.secondPhase R hq).run A x).1 = exchanged r n x := by
  exact congrArg (fun t : Dictionary.Three.Batch.Output (ZMod 2) r n => (UnitSecond.emit t.table).1)
    (HI.Carry.opening_eq R hq (UnitSecond.decode r n x).1.table)

#eval show IO Unit from do
  let f := Front.prepare (UnitBatch.directSeed (ZMod 2) 2) (by decide)
  let t := f.run (0 : PairMatrix (ZMod 2) 0 2) ()
  unless t.1.2.1.1 == #[false,false] && t.1.2.2 == (0,#[],#[]) do
    throw (IO.userError "wrong zero-height output")
  let a := prepared odd (by decide)
  let z := a.2.1
  unless z.1 == #[false,true] && z.2.1 == #[false,true,false] &&
      z.2.2.1 == #[(#[],#[]),(#[(0,0),(1,0)],#[(0,0),(0,1)])] &&
      z.2.2.2 == #[#[],#[(0,0),(0,0)],#[]] &&
      a.2.2 == (1,#[1,0,0],#[3,0,3]) && (Front.finished.run odd a).1 &&
      (Front.mask.run odd a).1 == z.1 do
    throw (IO.userError s!"wrong greedy slots {repr a}")
  let A := trap (ZMod 2)
  let b := prepared A (by decide)
  let w := b.2.1
  unless w.1 == #[true,false,false] && w.2.1 == #[false,false,true,true] &&
      w.2.2.1 == #[(#[(1,0),(1,0),(0,0)],#[(0,1),(0,0),(1,0)]),(#[],#[]),(#[],#[])] &&
      w.2.2.2 == #[#[],#[],#[(0,0),(0,1),(0,0)],#[(0,0),(0,0),(0,1)]] &&
      b.2.2 == (2,#[2,3,0,0],#[4,4,0,1]) && !(Front.finished.run A b).1 do
    throw (IO.userError s!"wrong unsaturated slots {repr b}")
  let d := UnitSecond.decode 4 3 w
  let u := UnitSecond.emit d.1.table
  unless u.1 == w && d.1.chosen == {0} && d.1.active == {2,3} do
    throw (IO.userError "lost slot between sweeps")
  let v := exchanged 4 3 w
  unless v.1 == #[false,true,true] && v.2.1 == #[false,false,false,false] &&
      v.2.2.1 == #[(#[],#[]),(#[(1,0),(1,0),(0,0)],#[(0,0),(0,1),(0,0)]),
        (#[(0,1),(0,0),(1,0)],#[(0,0),(0,0),(0,1)])] &&
      v.2.2.2 == #[#[],#[],#[],#[]] do
    throw (IO.userError s!"wrong restored slots {repr v}")
  IO.println "Checked zero-height, greedy, unsaturated and restored dictionary slots."

end Prepared

namespace Replay
open Dictionary.Three.Batch Dictionary.Three.Batch.Indexed

/- A repeated hit exercises the replay code even outside a legal history.
Neither selected label may be toggled off by its second insertion. -/
#eval show IO Unit from do
  let s : Selection 3 := {0}
  let Z : Finset (Fin 4) := {2,3}
  let i : ↥s := ⟨0,by decide⟩
  let j : New s := ⟨1,by decide⟩
  let k : New s := ⟨2,by decide⟩
  let x : ↥Z := ⟨2,by decide⟩
  let y : ↥Z := ⟨3,by decide⟩
  let p : Hit s Z := (((i,false),(i,true)),(j,k),(x,y),())
  let a := indexedApply s Z [p]
  let b := indexedApply s Z [p,p]
  unless a.1 == ({1,2},∅) && a.1 == b.1 && b.2 == a.2 + 12 do
    throw (IO.userError "incorrect repeated hit replay")
  let m : Bank s Z (ZMod 2) :=
    (fun h v => if v.val.val = 1+h.2.toNat then 1 else 0,
     fun _ t => if t.val.val = 2 then 1 else 0,
     fun _ => true)
  let u := pass (UnitBatch.directSeed (ZMod 2) 2) (by decide) s Z m
  unless u.1.pivots.isEmpty && u.1.visits == (Dense.pass s Z m).visits &&
      u.2 > u.1.visits do
    throw (IO.userError "dependent lower rows accepted")

end Replay

def twoByFour (x : ℕ) : PairMatrix (ZMod 2) 2 2 :=
  Matrix.of fun i j => if x.testBit (4*i.val + 2*j.1.val + j.2.toNat) then 1 else 0

def unitDet (A : PairMatrix (ZMod 2) 2 2) (j : Fin 2) : Bool :=
  A 0 (j,false) * A 1 (j,true) != A 1 (j,false) * A 0 (j,true)

def inspect (x : ℕ) : Bool :=
  let A := twoByFour x
  let result := Batch.solve A
  let expected := if unitDet A 0 || unitDet A 1 then 1 else 0
  let leftmost : Selection 2 := if unitDet A 0 then {0} else if unitDet A 1 then {1} else ∅
  let lifted := Reserve.solve (F := ZMod 2) (q := 2) (Equiv.refl _) A
  lifted.card == expected && (List.finRange 2).all (fun j =>
    !(decide (j ∈ lifted)) || unitDet A j) &&
  (Reserve.pipeline (F := ZMod 2) (q := 2) (Equiv.refl _) A).answer.2 == leftmost &&
  (Certified.pipeline (F := ZMod 2) (q := 2) (Equiv.refl _) A).answer.2 == leftmost &&
    Layered.solve A == leftmost &&
    (solve A).card == expected && result.card == expected && (List.finRange 2).all fun j =>
    !(decide (j ∈ result)) || unitDet A j

#eval show IO Unit from do
  let result := Batch.run (trap (ZMod 2))
  IO.println s!"Exchange example over F2: {repr result.1}"
  unless result.1 == [({0} : Selection 3), {1,2}] do
    throw (IO.userError "the exchange example must visit lengths 1,3")
  unless (UnitPhase.accelerated (trap (ZMod 2))).1 == result.1 do
    throw (IO.userError "numerical phase and reference disagree")
  unless (Batch.solve (trap (ZMod 3))) == {1,2} do
    throw (IO.userError "incorrect F3 exchange")
  unless (Batch.solve (0 : PairMatrix (ZMod 2) 0 0)) == ∅ do
    throw (IO.userError "empty input")
  unless (List.range 256).all inspect do
    throw (IO.userError "failed 2x4 binary determinant check")
  IO.println "Passed all 256 binary 2x4 matrices, the empty matrix and the two exchange examples."

/-- The two interior edges are chosen first. An improvement exchanges
all five edges of the six-vertex path. -/
def longPath : PairMatrix (ZMod 2) 6 5 :=
  Matrix.of fun i p =>
    let j : ℕ := match p.1.val with
      | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2 | _ => 4
    if i.val = j + p.2.toNat then 1 else 0

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

#eval show IO Unit from do
  let fast := Layered.run (trap (ZMod 5))
  unless fast.1 == [({0} : Selection 3), {1,2}] && fast.2 == {1,2} do
    throw (IO.userError "numerical length-three exchange failed over F5")
  let first := Stored.fast longPath
  let full := Layered.run longPath
  unless first.2 == {0,1} && full.2 == {2,3,4} && distance first.2 full.2 == 5 do
    throw (IO.userError "incorrect cutoff or missed length-five exchange")
  unless full.1 == [({0} : Selection 5),{0,1},{2,3,4}] do
    throw (IO.userError "unexpected path history")
  unless (Layered.solve (0 : PairMatrix (ZMod 2) 0 0)) == ∅ do
    throw (IO.userError "nonempty output on the empty instance")
  IO.println s!"Numerical exchange over F5: {repr fast.1}"
  IO.println s!"Length-five layer over F2: {repr full.1}"

#eval show IO Unit from do
  let x := Layered.run (trap ℚ)
  unless x.2 == {1,2} && (Layers.basic (trap ℚ)).2 == x.2 do
    throw (IO.userError "the two rational computations disagree")
  IO.println s!"Exact rational example: {repr x.1}"

def duplicate : PairMatrix (ZMod 2) 2 3 :=
  Matrix.of fun i j =>
    if j.1.val = 1 then 0 else if i.val = j.2.toNat then 1 else 0

#eval show IO Unit from do
  let sigma : ZMod 2 ≃ Fin 2 := Equiv.refl _
  let h := Algorithm.run sigma duplicate
  unless h.2.card == 1 && (0 ∈ h.2 || 2 ∈ h.2) && Dedup.count sigma duplicate == 2 do
    throw (IO.userError "duplicate compression or original label restoration failed")
  let w := WideExample.input (ZMod 2) 2 (by decide)
  let late := WideExample.measuredLate w
  unless late.1.1.isEmpty && late.1.2.card == 2 && late.2 == 4 do
    throw (IO.userError "incorrect rejected-layer count")
  IO.println s!"Duplicates restored to one original label. Rejected final candidates: {late.2}"

namespace Reduced27Example
open UMP

def nonzeros : ℕ → List ℕ
  | 10 => [0,1,10] | 11 => [4,10] | 12 => [10] | 13 => [2]
  | 14 => [3] | 15 => [1] | 16 => [5] | 17 => [6] | 18 => [7]
  | 19 => [8] | 20 => [9] | 21 => [11] | k => [k]

def input : PairMatrix (ZMod 2) 12 11 := Matrix.of fun i j =>
  if i.val ∈ nonzeros (2*j.1.val + j.2.toNat) then 1 else 0

/-- Local rectangle in row order 25,26,29 and column order 10,11,24,27.
Cofactors are computed before hiding the tip. -/
def minor (a b c : ℕ) : ZMod 2 :=
  let f := fun j : ℕ => if j ≤ 1 then (1 : ZMod 2) else 0
  let g := fun j : ℕ => if j = 1 ∨ j = 3 then (1 : ZMod 2) else 0
  let h := fun j : ℕ => if j = 2 then (1 : ZMod 2) else 0
  f a * (g b*h c - g c*h b) - f b * (g a*h c - g c*h a) + f c * (g a*h b - g b*h a)

#eval show IO Unit from do
  let s : Selection 11 := {0,1,2,3,4}
  let .hit t k x y := (HI.Reverse.execute input s 22 4).1
    | throw (IO.userError "missing length-seven contact")
  let v := HI.Reverse.project s t x y
  unless k == 3 && v == {0,1,5,8,9,10} && rankTest input s && rankTest input v do
    throw (IO.userError "nested positive cuts")
  let w := [minor 1 2 3, -minor 0 2 3, minor 0 1 3, -minor 0 1 2]
  let z := Shell.Border.project (fun j : ℕ => decide (j < 2)) (fun j => w[j]?.getD 0)
  unless w == [1,1,0,1] && (List.range 4).map z == [1,1,0,0] do
    throw (IO.userError "tip screening must follow cofactor evaluation")
  IO.println "Checked the rank-12 HI hit and the local cofactor with hidden tip 27."
end Reduced27Example

namespace Unit27Example
open UMP

def unitFlushTest : Bool :=
  let A : PairMatrix (ZMod 5) 5 3 := Matrix.of fun i p =>
    let k := if p.2 then 1 else 0
    if p.1 = 0 then if i.val = k then 1 else 0
    else if p.1 = 1 then if i.val = k ∨ i.val = 2+k then 1 else 0
    else if i.val = 2+k ∨ i.val = 4 then 1 else 0
  let p := Virtual.plan (3*2) (show 0 < 5 by decide) (show 0 < 3 by decide)
  let z := UnitBatch.Dense.finish p (UnitBatch.directSeed (ZMod 5) 2) (by decide) A
  match z.table.pairs[0], z.table.singles[4] with
  | some (x,y), some w => z.reads == 54 && z.probes == 162 && z.flushes == 2 &&
      x[2] == (4,0) && y[2] == (0,4) && w[2] == (1,1)
  | _, _ => false

#eval show IO Unit from do
  unless unitFlushTest do
    throw (IO.userError "straddling buffered unit update")
  IO.println "Checked the full unit table through two flushes, including a failed pair."
end Unit27Example

namespace Buffered27Example
open UMP
#eval show IO Unit from do
  let p := Virtual.plan (1*2) (show 0 < 2 by decide) (show 0 < 2 by decide)
  let A : PairMatrix (ZMod 2) 2 1 := Matrix.of fun i j =>
    if i.val = j.2.toNat then 1 else 0
  let z := HI.Face.Stair.Direct.buffered p (UnitBatch.directSeed (ZMod 2) 2) (by decide) A
  unless z.one.chosen == {0} && z.three.hits == 0 && z.run.suffixRun.last == {0} do
    throw (IO.userError "buffered prefix and carried suffix")
  IO.println "Checked a buffered prefix followed by the carried search."
end Buffered27Example

namespace DisjointPaths27

/-- All central edges precede the left and right edges of m disjoint paths. -/
def row (m : ℕ) (j : Fin (3*m) × Bool) :=
  4 * (j.1.val % m) + (if j.1.val < m then 1 else if j.1.val < 2*m then 0 else 2)
    + j.2.toNat

def check (m : ℕ) (hm : 0 < m) : Bool × ℕ × ℕ :=
  let A : PairMatrix (ZMod 2) (4*m) (3*m) := Matrix.of fun i j =>
    if i.val = row m j then 1 else 0
  let h : 0 < 4*m := by omega
  let p := Virtual.plan (3*m*2) h (show 0 < Virtual.rootUp (4*m) from Nat.succ_pos _)
  let w := HI.Face.Stair.Direct.buffered p (UnitBatch.directSeed (ZMod 2) 2) (by decide) A
  let z := w.three
  let M := Stored.unpack z.table
  let ok := w.one.chosen == Finset.univ.filter (fun i => i.val < m) &&
    w.one.active.card == 2*m && z.hits == m && z.active == ∅ &&
    w.run.suffixRun.last == z.chosen &&
    z.chosen == Finset.univ.filter (fun i => m ≤ i.val) &&
    (z.chosen.attach.sort (· ≤ ·)).all (fun i =>
      [false,true].all fun b => (List.finRange (3*m)).all fun j =>
        [false,true].all fun c =>
          M (.inl (i,b)) (j,c) == if row m (i.val,b) = row m (j,c) then 1 else 0)
  (ok,z.hits,z.visits)

#eval show IO Unit from do
  for k in List.range 4 do
    let m := k+1
    let (ok,hits,visits) := check m (Nat.succ_pos _)
    unless ok do throw (IO.userError s!"invalid packed two-panel run for {m} paths")
    IO.println s!"{m} paths, {hits} length-three pivots, {visits} stack visits."
end DisjointPaths27

namespace Band28Example

open HI.Face.Stair HI.Face.Stair.Layout

def menu (d : ℕ) : Menu (Fin d) d := fun i j => if j = 1 then [{i}] else []

def key {d : ℕ} : Coord (Fin d) (ZMod 2) 2 → ℕ × Bool
  | .inl i => (i.val,false)
  | .inr (.inl (i,_,_)) => (i.val+1,true)
  | .inr (.inr z) => if z.val = 0 then (0,true) else (d,false)

/-- A chain of d records. In the second test both outer edges use
the first singleton, forcing a rejection at the bottom panel. -/
def chain (d : ℕ) (tied : Bool) : Table (Fin d) (ZMod 2) (ZMod 2) 2 :=
  Matrix.of fun i j =>
    let u := key i
    let v := key j
    if u.1 = v.1 ∧ u.2 ≠ v.2 ∧ (u.1 ≠ d ∨ tied = false) then 1
    else if tied ∧ ((u = (0,true) ∧ v = (d,true)) ∨
      (u = (d,true) ∧ v = (0,true))) then 1 else 0

def test (a : ℕ) (tied : Bool) :=
  let d := 2*a+1
  let D := table (chain d tied) (fun _ _ => 1) (fun _ => 1) (menu d)
  let z := bandSweep Fin.val (fun i => 1-i.val%2) a Finset.univ D
  let L := fun _ : Fin d => 1
  let tip := fun i : Fin d => 1-i.val%2
  let Z : Finset (Fin 2) := Finset.univ
  let b := bandStack (ZMod 2) L (menu d) Fin.val tip a Z
  let probe := Root.UnitStep.Stack.Tower.monitor (ZMod 2) (Band L (menu d) Fin.val tip a Z)
    low high (bandOrder L (menu d) Fin.val tip a Z) (a+1) (centralPairs L (menu d) Fin.val tip a Z)
    (b.load D fun _ => true)
  let reads := ∑ j, ∑ u, (probe j u).2
  (z.pivots.length,z.visits,reads)

#eval show IO Unit from do
  for a in List.range 6 do
    let (k,v,r) := test a false
    let (m,w,s) := test a true
    unless k == 1 && m == 0 do throw (IO.userError s!"band sweep at depth {a+1}")
    IO.println s!"d={2*a+1}, {v} visits on a hit, {w} visits on a failed descent, {r}/{s} active probes."

end Band28Example

namespace Sweep29Example
open UMP UMP.Root.UnitStep.Stack

#eval show IO Unit from do
  let A : Fin 5 → Fin 4 → ZMod 2 := fun j i =>
    if i.val = (if j.val = 2 then 0 else if j.val < 2 then j.val else j.val-1) then 1 else 0
  let B : Fin 5 → Fin 5 → ZMod 2 := fun j i =>
    if j = 0 ∨ j = 4 then (if i.val < 2 then 1 else 0)
    else if i.val = j.val + 1 then 1 else 0
  let m := (B,A,fun _ : Fin 4 => true)
  let qs : List (Fin 5 × Fin 5) := [(0,4),(0,4),(0,1),(0,1),(2,3),(2,3)]
  let w := Failures.Watch.source (origin (X := Fin 4))
  let v := w.add (J := Fin 5) (F := ZMod 2) [0,1,2,3]
  let u := v.add (J := Fin 5) (F := ZMod 2) [0,1,2,3,4]
  let out := phase u.device qs m
  unless out.visits == 68 && out.state.2.1 == [(0,4)] && out.state.2.2.2.1 == [(0,2)] &&
      out.state.2.2.2.2.2.1 == [] do throw (IO.userError "recursive failure journal")
  IO.println s!"{out.visits} {out.state.2.1} {out.state.2.2.2.1} {out.state.2.2.2.2.2.1}"
  let d := Buffer.fastCommit (UnitBatch.directSeed (ZMod 2) 2) (by decide)
    (List.finRange 4) (List.finRange 5)
  let s := d (Buffer.start A) 1 2 0 1
  let t := d s 3 4 2 3
  unless s.full == 1 && s.tail.length == 0 && t.full == 1 && t.tail.length == 2 &&
      (s.read 3 2).val == 1 && (t.read 3 2).val == 0 do throw (IO.userError "buffered columns")
  IO.println s!"{s.full} {s.tail.length} {t.full} {t.tail.length} {(s.read 3 2).val} {(t.read 3 2).val}"
end Sweep29Example

namespace SpliceCheck
open UMP UMP.HI UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced UMP.HI.Reverse Finset


def box (T : Selection 5) : Finset (Node 5 0 0) :=
  (T ×ˢ (univ : Finset Bool)).image Sum.inl

def chart : State (Node 5 0 0) (ZMod 2) :=
  { (setup ({0,1} : Selection 5) (∅ : Finset (Fin 0)) 0).start (fun _ _ => 0) with
    cuts := {box univ,box {0,1},box {2,3}}
    tick := fun K => if K = box univ then 1 else 0 }

def ys (i : ↥(wallKids {0,1} ∅ chart 2 (box univ))) : Selection 5 :=
  if i.val = box {0,1} then {1} else {3}

/-- Trace the two strict children before their parent. The panel payload
here just records which calls have run, without asserting field validity. -/
def demo (J : Static.Wall 5 0 0) (old : Static.Cache 5 0 0 (ZMod 2)) (k : ℕ) :
    Static.Entry 5 0 0 (ZMod 2) :=
  if J = box univ then
    ⟨(old (box {0,1}) k).ids ++ (old (box {2,3}) k).ids, fun _ => 0⟩
  else ⟨[localSupport univ J], fun _ => 0⟩

#eval show IO Unit from do
  let r := Static.build demo (Static.scheduleWalls chart.cuts)
  let joined := (splice {0,2,4} ys).sort (· ≤ ·)
  unless (wallKids {0,1} ∅ chart 2 (box univ)).card == 2 && joined == [1,3,4] &&
      r.2 == 9 && (r.1 (box univ) 2).ids == [{0,1},{2,3}] &&
      (r.1 (box univ) 3).ids == [] do throw (IO.userError "wall order and splicing")

end SpliceCheck

namespace Physical29Example
open UMP UMP.HI.Face.Stair.Layout

/-- Two visible endpoints overlap in the middle coordinate. -/
def chart : Traversal (Fin 3) Unit (ZMod 5) 2 where
  coeff := fun _ _ => 1
  rows := fun _ => [()]
  live := fun i => decide (i ≠ 0)
  edges := [(1,2),(0,1)]
  shape := [(1,2),(0,1)]
  decode := fun e => if e.dst = 2 then {1} else {0}


#eval show IO Unit from do
  let v : Fin 3 → Fin 3 → ZMod 5 := ![0,![1,1,0],![0,1,1]]
  let z := chart.displayPanel v
  let rows := z.ids.map fun R => (List.finRange 3).map fun i => (z.read R i).val
  unless rows == [[4,0,1],[1,1,0]] do throw (IO.userError "shared physical coordinate")
  IO.println rows

end Physical29Example

namespace Sweep29Example
open UMP UMP.Root.UnitStep.Stack
def sample (F : Type) [Field F] : ℕ × F × F :=
  let A : Fin 2 → Fin 2 → F := fun i j => if i = j then 1 else 0
  let s := Buffer.fastCommit (UnitBatch.directSeed F 2)
    (by decide) (List.finRange 2) (List.finRange 2) (Buffer.start A) 0 1 0 1
  (s.full,s.read 0 0,s.read 1 1)
#eval show IO Unit from do
  let (f,x,y) := sample (ZMod 2)
  unless f == 1 && x.val == 0 && y.val == 0 do throw (IO.userError "identity update")
  IO.println s!"{f} {x.val} {y.val}"
end Sweep29Example

namespace Restore29Example
open UMP UMP.Panels.Exec.Buffering

def sample (F : Type) [Field F] [DecidableEq F] (ok : Bool) :
    Option (List (Fin 2)) × ℕ × Bool :=
  let a : Matrix (Fin 2) (Fin 2) F :=
    Matrix.of fun i j => if (if ok then 1-i else 0) = j then 1 else 0
  let z := panels (UnitBatch.directSeed F 2) (by decide)
    (List.finRange 2) (List.finRange 2) 2 [0,1] 1 [0,1] a
  let ids := z.1.bind fun t =>
    if t.1 0 1 = 1 ∧ t.1 1 0 = 1 ∧ t.1 0 0 = 0 ∧ t.1 1 1 = 0 then
      [0,1].mapM t.2
    else some []
  (ids,z.2.1,decide (0 < z.2.2))

#eval show IO Unit from do
  let good := sample (ZMod 2) true
  let fail := sample (ZMod 2) false
  unless good == (some [1,0],19,true) && fail == (none,10,false) do
    throw (IO.userError s!"restore {repr good}, {repr fail}")
  IO.println s!"restore {repr good}, {repr fail}"

end Restore29Example

namespace Solver32
open UMP UMP.HI.Face.Stair.Logged UMP.HI.Face.Stair.Logged.Compact

def path (k : ℕ) : PairMatrix (ZMod 2) (2*k+2) (2*k+1) :=
  Matrix.of fun i p =>
    let j := if p.1.val < k then 2*p.1.val+1 else 2*(p.1.val-k)
    if i.val = j+p.2.toNat then 1 else 0

def sample (k : ℕ) :=
  let p := Virtual.plan ((2*k+1)*2) (show 0 < 2*k+2 from Nat.succ_pos _)
    (show 0 < Virtual.rootUp (2*k+2) from Nat.succ_pos _)
  let R := UnitBatch.directSeed (ZMod 2) 2
  let z := fused R (by decide) p R (by decide) (path k)
  let a := z.1.1.1
  (a.one.chosen == Finset.univ.filter (fun i => i.val < k ∨ k = 0),a.three.hits,
    a.run.suffixRun.last == Finset.univ.filter (fun i => k ≤ i.val),
    a.one.work,a.events,(z.1.1.2.map (·.amount)).sum,(z.1.1.2.map (·.repair)).sum,z.1.2+z.2,accounted z)

#eval show IO Unit from do
  let res := sample 1
  unless res == (true,1,true,67736,15,0,0,0,67751) do
    throw (IO.userError s!"unexpected folded solver result {repr res}")
  IO.println s!"length-three hit and folded accounting {repr res}"
end Solver32

namespace ZeroExtension
open UMP.Dictionary.Three.Batch UMP.Dictionary.Three.Batch.Indexed
open UMP.Root.UnitStep.Stack

/-- Rank twelve with three disjoint paths. Append invisible pairs to the
two numerical panels. Check the actual read positions of all cursors.
The output sizes and cost increments concern order construction and the
initial Frame.reset alone. -/
def padded (k : ℕ) : Bool × ℕ :=
  let s : Selection (9+k) := Finset.univ.filter (fun i => i.val < 3)
  let Z : Finset (Fin 12) := {0,3,4,7,8,11}
  let o := orders s Z
  let first (j : New s) := 4*(j.val.val%3) + if j.val.val < 6 then 0 else 3
  let second (i : Old s) := i.1.val.val + if i.2 then 6 else 3
  let lower : New s → ↥Z → ZMod 2 := fun j z =>
    if j.val.val < 9 ∧ z.val.val = first j then 1 else 0
  let upper : Old s → New s → ZMod 2 := fun i j =>
    if j.val.val = second i then 1 else 0
  let z := Frame.reset (upper,lower,fun _ => true) o.1
  let good := (o.1.single.map (·.val.val) == [0,3,4,7,8,11]) &&
    o.1.fresh.length == 6+k && (o.1.old.map (fun i => (key s i).val) == List.range 6) &&
    (o.1.fresh.all fun j =>
      ((z.1.midAt j).head?.map (·.val.val)) == if j.val.val < 9 then some (first j) else none) &&
    (o.1.old.all fun i => ((z.1.topAt i).head?.map (·.val.val)) == some (second i))
  (good,o.2+z.2)

#eval show IO Unit from do
  let base := (padded 0).2
  let delta := (padded 1).2 - base
  for k in [0,1,5,32,128,512] do
    let t := padded k
    unless t.1 && delta > 0 && t.2 == base + k*delta do
      throw (IO.userError s!"rank-twelve zero extension {k}, {t}")
  IO.println s!"Rank-twelve order and scans, {base} + {delta} per extra zero pair."
end ZeroExtension

end Regression

namespace Regression.Fields
open UMP UMP.UnitCost

/- These examples run `Complete.core` itself. The small direct tensor is
for evaluation only. No fast multiplication bound is inferred from it. -/

/-- Two inner edges precede the perfect matching on a six-vertex path.
Scale each column by a nonzero rational to exercise exact division. -/
def rationalPath : PairMatrix ℚ 6 5 :=
  Matrix.of fun i p =>
    let j : ℕ := match p.1.val with
      | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2 | _ => 4
    if i.val = j + p.2.toNat then
      (if p.2 then (-1:ℚ) else 1) / ((j:ℚ) + 2)
    else 0

def binaryAlphabet : UnitAlphabet.Letters (ZMod 2) 2 :=
  let e : Fin 2 ≃ ZMod 2 := Equiv.refl _
  ⟨Vector.ofFn e, by
    have H : (fun i : Fin 2 => (Vector.ofFn e)[i.val]) = e := by
      funext i
      simp
    rw [H]
    exact e.bijective⟩

#eval show IO Unit from do
  let R := UnitBatch.directSeed ℚ 2
  let p := Complete.core R (by decide)
  let a := p.run (trap ℚ) ()
  let b := p.run rationalPath ()
  unless a.1 == #[false,true,true] && b.1 == #[false,false,true,true,true] do
    throw <| IO.userError "wrong output on the rational exchange examples"
  let B := UnitBatch.directSeed (ZMod 2) 2
  let u := (Complete.core B (by decide)).run duplicate ()
  let v := (Complete.program binaryAlphabet B (by decide)).run duplicate ()
  unless u.1 == #[true,false,false] && v.1 == #[false,false,true] do
    throw <| IO.userError "incorrect choice of a repeated pair or its representative"
  IO.println s!"Core over Q (lengths 3 and 5): {a.1}, {b.1}."
  IO.println s!"Repeated pair over F2, core and wrapper: {u.1}, {v.1}."

-- The width factor changes exactly at powers of 2^r.
example : UnitSearch.widthIndex 63 3 = 1 := by decide
example : UnitSearch.widthIndex 64 3 = 2 := by decide
example : UnitSearch.widthIndex 1 1 = 0 := by decide
example : UnitSearch.widthIndex 1000 20 = 0 := by decide

end Regression.Fields
