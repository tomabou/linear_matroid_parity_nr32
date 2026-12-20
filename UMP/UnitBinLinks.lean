import UMP.UnitBinCode

/-!
# Reading a bucket without searching the input

A chain ends at a distinguished out-of-range record. The entry at
every earlier pointer survives each simultaneous insertion. Even the
test at the end of a chain is charged.
-/
namespace UMP.UnitCost.Bins
open Positions
variable {V : Type} {rows : Array V} {links : Array ℕ} {p m k : ℕ} {xs : List V}

inductive Chain (rows : Array V) (links : Array ℕ) (m : ℕ) : ℕ → List V → Prop where
  | empty : Chain rows links m rows.size []
  | more {p q x l} : p < m → rows[p]? = some x → links[p]? = some q →
      Chain rows links m q l → Chain rows links m p (x :: l)

theorem Chain.keep (h : Chain rows links m p xs) (u : ℕ) :
    Chain rows (links.setIfInBounds m u) (m+1) p xs := by
  induction h with
  | empty => exact .empty
  | more lt eq step _ ih =>
    exact .more (Nat.lt_succ_of_lt lt) eq
      ((Array.getElem?_setIfInBounds_ne (Ne.symm lt.ne)).trans step) ih

def read (rows : Array V) (links : Array ℕ) : ℕ → ℕ → List V × ℕ
  | 0,_ => ([],1)
  | k+1,i =>
    match rows[i]?,links[i]? with
    | some x, some j =>
      let z := read rows links k j
      (x :: z.1,12+z.2)
    | _,_ => ([],8)

theorem Chain.read_eq (h : Chain rows links m p xs) (fuel : xs.length ≤ k) :
    let z := read rows links k p
    z.1 = xs ∧ z.2 ≤ 8 + 12*xs.length := by
  induction h generalizing k with
  | empty => cases k <;> simp [read]
  | more _ eq step _ ih =>
    cases k with
    | zero => simp at fuel
    | succ k =>
      obtain ⟨e,cost⟩ := ih (Nat.le_of_succ_le_succ fuel)
      simp only [read,eq,step,e,true_and,List.length_cons]
      omega

def start (s : State) (j : ℕ) := s.2.1[j]?.getD 0

theorem chain_push {s : State} {b : Input} {x : V}
    (lt : m < s.2.2.size) (val : rows[m]? = some x)
    (j : ℕ) (addr : j < s.2.1.size)
    (seen : Chain rows s.2.2 m (start s j) xs) :
    let z := link b m s
    Chain rows z.2.2 (m+1) (start z j) (if b.2[m]?.getD 0 = j then x :: xs else xs) := by
  have keep := seen.keep (start s (b.2[m]?.getD 0))
  by_cases e : b.2[m]?.getD 0 = j
  · simp only [link,start,e,ite_true,Array.getElem?_setIfInBounds_self_of_lt addr,
      Option.getD_some]
    rw [e] at keep
    exact .more (Nat.lt_succ_self _) val (Array.getElem?_setIfInBounds_self_of_lt lt) keep
  · simp only [link,start,ite_false,e,Array.getElem?_setIfInBounds_ne e]
    exact keep

end UMP.UnitCost.Bins
