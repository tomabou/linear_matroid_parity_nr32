import UMP
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic

/-!
# Running the programs on inputs from the paper

After building UMP, use `lake env lean --run examples/Paper.lean width`.
The larger `blocking` example can take much longer under the interpreter.
Both use an elementary tensor for ordinary matrix multiplication.
The printed charges are evaluations of the cost model for this tensor.
They are neither elapsed times nor estimates of the asymptotic constants.
-/
namespace PaperExamples
open UMP UMP.UnitCost Rect Finset

/-- Index the scalar products in the usual three-loop formula. -/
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

def binaryAlphabet : UnitAlphabet.Letters (ZMod 2) 2 :=
  let e : Fin 2 ≃ ZMod 2 := Equiv.refl _
  ⟨Vector.ofFn e, by
    have H : (fun i : Fin 2 => (Vector.ofFn e)[i.val]) = e := by
      funext i
      simp
    rw [H]
    exact e.bijective⟩

/-- A rank-two instance with 65 distinct ordered pairs over the rationals. -/
def distinctPairs : PairMatrix ℚ 2 65 :=
  Matrix.of fun i p =>
    if p.2 then (if i = 1 then 1 else 0)
    else (if i = 0 then ((p.1.val : ℚ) + 1) else 0)

/-- Every pair is a copy of the two standard basis columns. -/
def copies : PairMatrix (ZMod 2) 2 65 :=
  Matrix.of fun i p => if i.val = p.2.toNat then 1 else 0

def width : IO Unit := do
  let r := directSeed ℚ 2
  let p := Complete.core r (by decide)
  let a := p.run distinctPairs ()
  let b := directSeed (ZMod 2) 2
  let u := (Complete.core b (by decide)).run copies ()
  let v := (Complete.program binaryAlphabet b (by decide)).run copies ()
  let first := (Array.replicate 65 false).set! 0 true
  let last := (Array.replicate 65 false).set! 64 true
  unless UnitSearch.widthIndex 65 2 == 3 && a.1 == first && u.1 == first && v.1 == last do
    throw <| IO.userError s!"Unexpected result for 65 pairs: {repr a.1}, {repr u.1}, {repr v.1}"
  IO.println "r = 2, n = 65, h = 3. Pair numbers below start at zero."
  IO.println s!"Q  | 65 distinct pairs | core    | selected 0  | charge {a.2}"
  IO.println s!"F2 | 65 equal pairs    | core    | selected 0  | charge {u.2}"
  IO.println s!"F2 | 65 equal pairs    | wrapper | selected 64 | charge {v.2}"

/-- Two six-vertex paths and seven isolated pairs. The short phase
accounts for two gains after the first two sweeps. -/
def twinPaths : PairMatrix (ZMod 2) 26 17 :=
  Matrix.of fun i p =>
    let j := p.1.val
    let edge : ℕ := match j % 5 with
      | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2 | _ => 4
    let row := if j < 10 then 6*(j/5) + edge else 12+2*(j-10)
    if i.val = row + p.2.toNat then 1 else 0

/-- The `Receipt.process_eq` theorem identifies the collapsed report
with the result and charge of `Complete.core`. Looking at the report
makes it possible to test that two gains share one short search. -/
def blocking : IO Unit := do
  let R := directSeed (ZMod 2) 2
  let bill := Receipt.process R (by decide) twinPaths
  let z := Receipt.collapse bill
  let wanted := (List.range 17).toArray.map (fun j => decide (10 ≤ j ∨ 2 ≤ j % 5))
  let count := fun k : Receipt.Kind => (bill.2.filter (fun x => x.1 == k)).length
  unless z.1 == wanted && count .search == 2 && count .freeze == 1 &&
      count .root == 1 && count .exchange == 1 && count .trail == 0 do
    throw <| IO.userError s!"Unexpected twin-path run {repr z}, {repr bill.2}"
  IO.println s!"Twin paths over F2, 11 to 13. One short hit and the final miss. Cost {z.2}."
  IO.println s!"Mask {z.1}"
  IO.println s!"Searches {count .search}, freezes {count .freeze}, restorations {count .exchange}."

end PaperExamples

def main (args : List String) : IO UInt32 := do
  match args with
  | ["width"] => PaperExamples.width
  | ["blocking"] => PaperExamples.blocking
  | _ =>
    IO.eprintln "Usage: lean --run examples/Paper.lean (width | blocking)"
    return 2
  return 0
