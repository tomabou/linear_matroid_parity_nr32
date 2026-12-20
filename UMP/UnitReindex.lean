import UMP.UnitModel

/-!
# Exact scalar expansion of the input rebinding rule

The binder has no information about the selection problem or even
the purpose of the indices. The external input has to be changed for
its body. Here we check the entire copy, including invalid indices,
using just scalar expressions, guards and nested tabulation.
-/
namespace UMP.UnitCost.Reindex
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ}
    (A : PairMatrix F r n)

abbrev Keys := ℕ × Array ℕ
abbrev Args := (Keys × ℕ) × ℕ

def atSide (b : Bool) : Code F (ℕ × ℕ) F := .pipe (.both .arg (.bit b)) .entry

def cellPair : Code F Args (F × F) :=
  let a : Code F Args (Array ℕ) := .pipe (.pipe .fst .fst) .snd
  let j : Code F Args ℕ := .pipe .fst .snd
  let k : Code F Args ℕ := .pipe (.both (.both a j) .pairs) .read
  .pipe (.both .snd k) (.both (atSide false) (atSide true))

def copy : Code F Keys (Array (Array (F × F))) :=
  .tab .fst (.tab .rows cellPair)

theorem cellPair_run (m : ℕ) (a : Array ℕ) (j i : ℕ) :
    cellPair.run A (((m,a),j),i) = (fetchPair A a j i,32) := rfl

theorem copy_run (m : ℕ) (a : Array ℕ) :
    copy.run A (m,a) =
      ((gatherPairs A m a).toArray.map Vector.toArray,copyFee m r) := by
  simp only [copy,Code.run,build,cellPair_run,sum_const,card_range,smul_eq_mul,copyFee,Prod.mk.injEq]
  constructor
  · apply Array.ext
    · simp [gatherPairs]
    · intro i hi _
      simp [gatherPairs,Vector.ofFn]
  · ring

omit [DecidableEq F] in
theorem indexed_cell (m : ℕ) (a : Array ℕ) (i : Fin r) (j : Fin m) (b : Bool) :
    indexed A m a i (j,b) = cell A i (a[j.val]?.getD n) b := by
  cases b <;> simp [indexed,gatherPairs,fetchPair]

theorem run {X Y : Type} (m : ℕ) (a : Array ℕ) (p : Code F X Y) (x : X) :
    let t := copy.run A (m,a)
    let z := p.run (indexed A m a) x
    (Code.onPairs p).run A ((m,a),x) = (z.1,t.2+z.2+4) := by
  rw [copy_run]
  rfl

end UMP.UnitCost.Reindex
