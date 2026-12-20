import UMP.UnitPositions

/-!
# The two physical arrays behind a page of member lists

The input gives a number of buckets and one destination per vertex,
in reverse input order. A destination outside the head array denotes
an absent owner. One simultaneous write pushes the vertex and sets
its successor to the previous head. Both arrays use only natural
numbers. The empty pointer is the size of the input array.
-/
namespace UMP.UnitCost.Bins
open Positions
variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}

abbrev Input := ℕ × Array ℕ
abbrev Frame := (Input × ℕ) × State

def push : Code F Frame Write :=
  let i : Code F Frame ℕ := .pipe .fst .snd
  let src : Code F Frame (Array ℕ) := .pipe (.pipe .fst .fst) .snd
  let key : Code F Frame ℕ := .pipe (.both (.both src i) .zero) .read
  let head : Code F Frame (Array ℕ) := .pipe (.pipe .snd .snd) .fst
  let old : Code F Frame ℕ := .pipe (.both (.both head key) .zero) .read
  .both (.both .zero (.bit false)) (.both (.both key i) (.both i old))

def distribute : Code F Input State :=
  let n : Code F Input ℕ := .pipe .snd .size
  let heads : Code F Input (Array ℕ) := .tab .fst (.pipe .fst n)
  let links : Code F Input (Array ℕ) := .tab n .zero
  .drive .index (tables F) n .zero (.both heads links) push

variable (M : PairMatrix F r n) (b : Input)

def initial (b : Input) : State :=
  (0,Array.ofFn (fun _ : Fin b.1 => b.2.size), blank b.2.size)

def link (b : Input) (i : ℕ) (s : State) : State :=
  let k := b.2[i]?.getD 0
  (0,s.2.1.setIfInBounds k i,s.2.2.setIfInBounds i (s.2.1[k]?.getD 0))

def write := (tables F).step (fun i s => push.run M ((b,i),s))

theorem write_eq (i : ℕ) (s : State) :
    (write M b i s).1 = (link b i s,false) ∧ (write M b i s).2 ≤ 71 := by
  simp [write,tables,Local.step,Local.put,push,Code.run,link]

def passage (m : ℕ) := stopping (write M b) (List.range m) (initial b)

theorem passage_succ (m : ℕ) :
    (passage M b (m+1)).1 = link b m (passage M b m).1 := by
  have go (i) (s) := congrArg Prod.snd (write_eq M b i s).1
  unfold passage
  rw [List.range_succ,stopping_append _ go]
  exact congrArg Prod.fst (write_eq M b _ _).1

theorem distribute_spec :
    let z := distribute.run M b
    z.1 = (passage M b b.2.size).1 ∧ z.2 ≤ 25 + 12*b.1 + 82*b.2.size := by
  have cost := stopping_le (write M b) 71 (fun i s => (write_eq M b i s).2)
      (List.range b.2.size) (initial b)
  simp only [List.length_range] at cost
  unfold distribute
  rw [drive_spec]
  simp only [Code.run,build,Finset.sum_const,Finset.card_range,smul_eq_mul,
    Local.copy,tables,Array.size_ofFn]
  refine ⟨rfl,?_⟩
  unfold initial blank write tables at cost
  omega

end UMP.UnitCost.Bins
