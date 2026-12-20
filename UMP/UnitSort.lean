import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Stable ordering with a charged scalar comparator

The split is contiguous. This matters for the order in which old pending
entries with the same parent are appended. A record is passed by its address.
The merge allocates a fresh output list and copies even the unused tail.
We reserve a comparison for every emitted record, including the tail, so
the charge depends only on the length, even on an unordered input.

The argument w is a bound on the scalar cost of the *particular* comparator.
It is used internally, never supplied by the input matrix or program.
-/
namespace UMP.UnitOrder
variable {α : Type}

def weave (cmp : α → α → Bool) (w : ℕ) :
    List α → List α → List α × ℕ
  | [], [] => ([],3)
  | a::l, [] =>
    let z := weave cmp w l []
    (a :: z.1,z.2 + (w+12))
  | [], b::r =>
    let z := weave cmp w [] r
    (b :: z.1,z.2 + (w+12))
  | a::l, b::r =>
    if cmp a b then
      let z := weave cmp w l (b::r)
      (a :: z.1,z.2 + (w+12))
    else
      let z := weave cmp w (a::l) r
      (b :: z.1,z.2 + (w+12))
termination_by l r => l.length + r.length

theorem weave_spec (cmp : α → α → Bool) (w : ℕ) (l r : List α) :
    weave cmp w l r = (l.merge r cmp,3+(l.length+r.length)*(w+12)) := by
  induction l, r using weave.induct cmp w with
  | case1 => simp [weave]
  | case2 a l ih | case3 a l ih =>
    rw [weave,ih]
    simp
    ring
  | case4 a l b r yes ih =>
    rw [weave,List.merge,ite_eq_left yes,ite_eq_left yes,ih]
    simp
    ring
  | case5 a l b r no ih =>
    rw [weave,List.merge,ite_eq_right no,ite_eq_right no,ih]
    simp
    ring

open List.MergeSort.Internal in
def stable (cmp : α → α → Bool) (w : ℕ) : List α → List α × ℕ
  | [] => ([],3)
  | [a] => ([a],4)
  | a::b::xs =>
    let v := splitInTwo ⟨a::b::xs,rfl⟩
    have := by simpa using v.1.2
    have := by simpa using v.2.2
    let l := stable cmp w v.1.1
    let r := stable cmp w v.2.1
    let z := weave cmp w l.1 r.1
    (z.1, l.2+r.2+z.2+12+12*(xs.length+2))
termination_by xs => xs.length

open List.MergeSort.Internal in
theorem stable_spec (cmp : α → α → Bool) (w d : ℕ) (xs : List α) (cap : xs.length ≤ 2^d) :
    (stable cmp w xs).1 = xs.mergeSort cmp ∧
      (stable cmp w xs).2 ≤ 3 + xs.length * (4+d*(w+40)) := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [stable]
    | cons a l =>
      cases l with
      | nil => simp [stable]
      | cons b l => simp at cap
  | succ d ih =>
    match xs with
    | [] => simp [stable]
    | [a] => simp [stable]; omega
    | a::b::l =>
      let v := splitInTwo ⟨a::b::l,rfl⟩
      have left := v.1.2
      have right := v.2.2
      rw [pow_succ] at cap
      simp only [List.length_cons] at cap left right
      obtain ⟨leq,lc⟩ := ih v.1.1 (by omega)
      obtain ⟨req,rc⟩ := ih v.2.1 (by omega)
      have total : v.1.1.length + v.2.1.length = l.length+2 := by omega
      have both := Nat.add_le_add lc rc
      rw [Nat.add_add_add_comm,← Nat.add_mul,total] at both
      rw [stable,List.mergeSort]
      dsimp only
      unfold v at leq req total both
      rw [leq,req,weave_spec,List.length_mergeSort,List.length_mergeSort,total]
      refine ⟨rfl,?_⟩
      simp only [List.length_cons]
      nlinarith only [both]

open List.MergeSort.Internal in
theorem stable_eq (cmp : α → α → Bool) (w : ℕ) (xs : List α) :
    (stable cmp w xs).1 = xs.mergeSort cmp :=
  (stable_spec cmp w xs.length xs (Nat.lt_two_pow_self).le).1

end UMP.UnitOrder

namespace UMP.UnitOrder
variable {α : Type}

/-- The cost of all the copies and of the reserved comparisons is
independent of the permutation of the input. -/
theorem stable_charge (cmp : α → α → Bool) (w : ℕ) (xs ys : List α)
    (e : xs.length = ys.length) :
    (stable cmp w xs).2 = (stable cmp w ys).2 := by
  induction xs using stable.induct cmp w generalizing ys with
  | case1 => simp only [List.length_nil] at e; rw [List.eq_nil_of_length_eq_zero e.symm]
  | case2 a =>
    cases ys with
    | nil => simp at e
    | cons b l =>
      have h : l = [] := by simpa using e.symm
      simp [h,stable]
  | case3 a b l u _ _ left right =>
    match ys with
    | [] => simp at e
    | [_] => simp at e
    | x::y::r =>
      let v := List.MergeSort.Internal.splitInTwo ⟨x::y::r,rfl⟩
      have fst : u.1.1.length = v.1.1.length := by rw [u.1.2,v.1.2,e]
      have snd : u.2.1.length = v.2.1.length := by rw [u.2.2,v.2.2,e]
      have lo := left _ fst
      have hi := right _ snd
      unfold u v at fst snd lo hi
      simp only [List.length_cons,Nat.succ.injEq] at e
      rw [stable,stable]
      dsimp only
      rw [lo,hi,weave_spec,weave_spec,stable_eq,stable_eq,stable_eq,stable_eq]
      simp only [List.length_mergeSort,fst,snd,e]

variable (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r]

private theorem stable_perm (w : ℕ) (l k : List α) (h : l.Perm k) :
    stable (fun x y => decide (r x y)) w l = stable (fun x y => decide (r x y)) w k := by
  refine Prod.ext ?_ (stable_charge _ _ _ _ h.length_eq)
  rw [stable_eq,stable_eq]
  exact congrArg (fun z : Multiset α => z.sort r) (Quot.sound h)

def records (w : ℕ) (s : Finset α) : List α × ℕ :=
  Quot.liftOn s.val (stable (fun x y => decide (r x y)) w) (stable_perm r w)

theorem records_spec (w d : ℕ) (s : Finset α) (cap : s.card ≤ 2^d) :
    (records r w s).1 = s.sort r ∧ (records r w s).2 ≤ 3 + s.card * (4+d*(w+40)) := by
  rcases s with ⟨m,h⟩
  induction m using Quot.inductionOn with
  | _ xs => exact stable_spec (fun x y => decide (r x y)) w d xs cap

theorem records_eq (w : ℕ) (s : Finset α) : (records r w s).1 = s.sort r :=
  (records_spec r w s.card s Nat.lt_two_pow_self.le).1

end UMP.UnitOrder
