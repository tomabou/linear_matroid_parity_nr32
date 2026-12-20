import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-!
# A finite-alphabet trie with an explicit count of visits and writes

Children of a nonempty node are accessed through a tabulated vector.
The count records one visit per query node, one node write and q child
slots at each rebuilt edge, plus the terminal node write. We keep the
representatives in a list, with insertion by cons. These are abstract
operation counts, independent of Lean's runtime allocation strategy.
-/

namespace UMP.Dedup

inductive Trie (q : ℕ) (α : Type) where
  | empty
  | node (value : Option α) (children : Fin q → Trie q α)

namespace Trie

variable {q : ℕ} {α : Type}

def value : Trie q α → Option α
  | .empty => none
  | .node x _ => x

def child : Trie q α → Fin q → Trie q α
  | .empty => fun _ => .empty
  | .node _ c => c

/-- Materialize each node's table on update so lookups do not traverse a
chain of pending point updates. -/
def table (f : Fin q → Trie q α) : Fin q → Trie q α :=
  let a := Vector.ofFn f
  fun i => a[i.val]

@[simp] theorem table_apply (f : Fin q → Trie q α) (i : Fin q) :
    table f i = f i := by
  simp [table]

def read : List (Fin q) → Trie q α → Option α × ℕ
  | [], t => (t.value, 1)
  | b :: l, t =>
    let ans := read l (t.child b)
    (ans.1, ans.2 + 1)

def write : List (Fin q) → α → Trie q α → Trie q α × ℕ
  | [], x, t => (.node (some x) t.child, 1)
  | b :: l, x, t =>
    let ans := write l x (t.child b)
    let children := table (fun i => if i = b then ans.1 else t.child i)
    (.node t.value children, ans.2 + (q + 1))

theorem read_count (l : List (Fin q)) (t : Trie q α) :
    (read l t).2 = l.length + 1 := by
  induction l generalizing t with
  | nil => rfl
  | cons b l ih => simp [read, ih]

theorem write_count (l : List (Fin q)) (x : α) (t : Trie q α) :
    (write l x t).2 = (q + 1) * l.length + 1 := by
  induction l generalizing t with
  | nil => simp [write]
  | cons b l ih =>
    simp only [write, ih, List.length_cons]
    ring

@[simp] theorem read_empty (l : List (Fin q)) :
    (read l (.empty : Trie q α)).1 = none := by
  induction l with
  | nil => rfl
  | cons b l ih => simpa [read, child] using ih

theorem read_write (l k : List (Fin q)) (x : α) (t : Trie q α) :
    (read k (write l x t).1).1 = if k = l then some x else (read k t).1 := by
  induction l generalizing k t with
  | nil => cases k <;> simp [read, write, value, child]
  | cons a l ih =>
    cases k with
    | nil => simp [read, write, value]
    | cons b k =>
      by_cases h : b = a
      · subst b
        simp [read, write, child, ih]
      · simp [read, write, child, h]

end Trie

variable {α : Type} {q : ℕ}

/-- Survivors' order is a subsequence of the input order. For a repeated
key the last label survives, because we process the tail first. -/
structure State (q : ℕ) (α : Type) where
  index : Trie q α
  kept : List α
  work : ℕ

variable (key : α → List (Fin q))

/-- Along with trie visits and writes, count each symbol of each input, one
step per input label, and a cons for each retained label. -/
def step (x : α) (s : State q α) : State q α :=
  let k := key x
  let a := s.index.read k
  let w := s.work + k.length + 1 + a.2
  match a.1 with
  | some _ => { s with work := w }
  | none =>
    let b := s.index.write k x
    ⟨b.1, x :: s.kept, w + b.2 + 1⟩

def scan : List α → State q α
  | [] => ⟨.empty, [], 0⟩
  | x :: xs => step key x (scan xs)

structure Valid (xs : List α) (s : State q α) : Prop where
  nodup : s.kept.Nodup
  subset : ∀ x ∈ s.kept, x ∈ xs
  reflects : ∀ x ∈ s.kept, (s.index.read (key x)).1 = some x
  sound : ∀ k x, (s.index.read k).1 = some x → x ∈ s.kept ∧ k = key x
  covers : ∀ x ∈ xs, ∃ y ∈ s.kept, key y = key x

theorem Valid.step {xs : List α} {s : State q α} (h : Valid key xs s) (x : α) :
    Valid key (x :: xs) (step key x s) := by
  cases hr : (s.index.read (key x)).1 with
  | some y =>
    simp only [Dedup.step, hr]
    refine ⟨h.nodup, fun i hi => List.mem_cons_of_mem _ (h.subset i hi),
      h.reflects, h.sound, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi'
    · obtain ⟨hy, he⟩ := h.sound _ _ hr
      exact ⟨y, hy, he.symm⟩
    · exact h.covers i hi'
  | none =>
    simp only [Dedup.step, hr]
    have miss : x ∉ s.kept := fun hx => by
      have he := h.reflects x hx
      rw [hr] at he
      contradiction
    refine ⟨List.nodup_cons.mpr ⟨miss, h.nodup⟩, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact List.mem_cons.mpr ((List.mem_cons.mp hi).imp_right (h.subset i))
    · intro i hi
      rw [Trie.read_write]
      rcases List.mem_cons.mp hi with rfl | hi'
      · simp
      · have he := h.reflects i hi'
        have hn : key i ≠ key x := fun e => by
          rw [e, hr] at he
          contradiction
        exact (ite_eq_right hn).trans he
    · intro k i hi
      rw [Trie.read_write] at hi
      split at hi
      · cases hi
        exact ⟨List.mem_cons_self, by assumption⟩
      · obtain ⟨hi', he⟩ := h.sound k i hi
        exact ⟨List.mem_cons_of_mem _ hi', he⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨y, hy, he⟩ := h.covers i hi'
        exact ⟨y, List.mem_cons_of_mem _ hy, he⟩

theorem scan_valid (xs : List α) : Valid key xs (scan key xs) := by
  induction xs with
  | nil =>
    constructor <;> simp [scan]
  | cons x xs ih => exact ih.step key x

theorem step_count (x : α) (s : State q α) :
    (step key x s).work ≤ s.work + ((q + 3) * (key x).length + 4) := by
  cases hr : (s.index.read (key x)).1 with
  | some y =>
    simp only [step, hr, Trie.read_count]
    rw [Nat.add_mul]
    omega
  | none =>
    simp only [step, hr, Trie.read_count, Trie.write_count]
    exact le_of_eq (by ring)

theorem scan_count {d : ℕ} (h : ∀ x, (key x).length = d) (xs : List α) :
    (scan key xs).work ≤ xs.length * ((q + 3) * d + 4) := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [scan, List.length_cons, Nat.succ_mul]
    apply (step_count _ _ _).trans
    rw [h]
    exact Nat.add_le_add_right ih _

end UMP.Dedup
