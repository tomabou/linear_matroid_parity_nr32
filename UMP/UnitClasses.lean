import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Nodup

/-!
# Constant-time class reads, scalar writes and block concatenation

A slot of the directory stores a physical group, not a logical bud.
An active group stores its title, population and one member list.
Only the smaller list is traversed when coalescing. The old head of the
larger list becomes the tail of the concatenation, and a single title
change suffices even if the larger list belongs to the retired bud.

The functions denoting arrays below have the usual destructive-update
interpretation. The directory is threaded linearly. A cell read uses
one index. See also the point-write refinement at the end of the file.
-/
namespace UMP.UnitClasses
open Finset
variable {V : Type}

structure Dir (V : Type) where
  ptr : V → V
  title : V → V
  bag : V → List V
  size : V → ℕ

def init (V : Type) : Dir V := ⟨id,id,fun x => [x],fun _ => 1⟩

namespace Dir
variable {d : Dir V} {i j : V}

def name (d : Dir V) (x : V) := d.title (d.ptr x)

structure Good (d : Dir V) : Prop where
  eq : ∀ x y, d.name x = d.name y → d.ptr x = d.ptr y
  loc : ∀ x i, x ∈ d.bag i ↔ d.ptr x = i
  nd : ∀ i, (d.bag i).Nodup
  len : ∀ i, d.size i = (d.bag i).length

theorem good_init : (init V).Good := by
  constructor <;> simp [init,name]

theorem Good.positive (h : d.Good) (x : V) : 0 < d.size (d.ptr x) := by
  rw [h.len]
  exact List.length_pos_of_mem ((h.loc _ _).mpr rfl)

variable [DecidableEq V]

def assign (i : V) : List V → (V → V) → V → V
  | [], p => p
  | x::xs, p => assign i xs (Function.update p x i)

theorem assign_spec (i : V) (l : List V) (p : V → V) (x : V) :
    assign i l p x = if x ∈ l then i else p x := by
  induction l generalizing p with
  | nil => simp [assign]
  | cons a l ih =>
    rw [assign,ih]
    by_cases ha : x = a <;> simp [Function.update,ha]

/-- The keys i,j are physical. Move j to i. Count the two list
traversals (point stores, concatenation) independently. -/
def move (d : Dir V) (i j b : V) : Dir V :=
  ⟨assign i (d.bag j) d.ptr,
   Function.update d.title i b,
   Function.update (Function.update d.bag j []) i (d.bag j ++ d.bag i),
   Function.update (Function.update d.size j 0) i (d.size j + d.size i)⟩

theorem Good.move_ptr (h : d.Good) (i j b x : V) :
    (d.move i j b).ptr x = if d.ptr x = j then i else d.ptr x := by
  simp [move,assign_spec,h.loc]

theorem Good.move_loc (h : d.Good) (ne : i ≠ j) (b x k : V) :
    x ∈ (d.move i j b).bag k ↔ (d.move i j b).ptr x = k := by
  rw [h.move_ptr]
  by_cases ki : k = i
  · subst k
    simp [move,h.loc]
    grind
  by_cases kj : k = j
  · subst k
    simp [move,ki]
    split <;> simp_all
  simp only [move,Function.update_of_ne ki,Function.update_of_ne kj,h.loc]
  split <;> grind

theorem Good.move_nd (h : d.Good) (ne : i ≠ j) (b k : V) :
    ((d.move i j b).bag k).Nodup := by
  by_cases ki : k = i
  · subst k
    simp only [move,Function.update_self]
    exact List.nodup_append.mpr ⟨h.nd _,h.nd _,fun x hx y hy e =>
      ne (((h.loc _ _).mp hy).symm.trans (e ▸ (h.loc _ _).mp hx))⟩
  by_cases kj : k = j <;> simp [move,Function.update,ki,kj,h.nd,ne.symm]

theorem Good.move_len (h : d.Good) (i j b k : V) :
    (d.move i j b).size k = ((d.move i j b).bag k).length := by
  simp only [move,Function.update_apply]
  split_ifs <;> simp [h.len]

/-- The public operation is directional. It retains the first
argument's title irrespective of the actual direction of movement. -/
def link (d : Dir V) (x y : V) : Dir V × ℕ :=
  let a := d.ptr x
  let b := d.ptr y
  if a = b then (d,5)
  else if d.size a ≤ d.size b then
    (d.move b a (d.title a),24+16*d.size a)
  else
    (d.move a b (d.title a),24+16*d.size b)

def touched (d : Dir V) (x y z : V) := d.ptr z = d.ptr x ∨ d.ptr z = d.ptr y

theorem Good.moved_name (h : d.Good) (i j t x : V) :
    (d.move i j t).name x =
      if d.ptr x = i ∨ d.ptr x = j then t else d.name x := by
  rw [name,h.move_ptr]
  by_cases a : d.ptr x = j <;> by_cases b : d.ptr x = i <;>
    simp [move,name,a,b]

theorem Good.link_name (h : d.Good) (x y z : V) :
    (d.link x y).1.name z = if d.name z = d.name y then d.name x else d.name z := by
  have iff (a b : V) : d.name a = d.name b ↔ d.ptr a = d.ptr b :=
    ⟨h.eq _ _,congrArg d.title⟩
  unfold link
  dsimp only
  split
  · rename_i e
    rw [← iff] at e
    split <;> grind
  · split <;> dsimp only <;> rw [h.moved_name] <;> simp only [← iff, show d.title (d.ptr x) = d.name x from rfl] <;> grind

private theorem Good.link_aux (h : d.Good) (x y i j : V) (ne : i ≠ j)
    (keys : i = d.ptr x ∧ j = d.ptr y ∨ i = d.ptr y ∧ j = d.ptr x) :
    (d.move i j (d.name x)).Good := by
  refine ⟨?_,h.move_loc ne _,h.move_nd ne _,h.move_len _ _ _⟩
  intro a b eq
  rw [h.moved_name,h.moved_name] at eq
  rw [h.move_ptr,h.move_ptr]
  split_ifs at * <;> grind [Good.eq]

theorem Good.link (h : d.Good) (x y : V) : (d.link x y).1.Good := by
  dsimp only [Dir.link]
  split
  · exact h
  · rename_i ne
    split
    · exact h.link_aux x y _ _ (Ne.symm ne) (.inr ⟨rfl,rfl⟩)
    · exact h.link_aux x y _ _ ne (.inl ⟨rfl,rfl⟩)

end Dir
end UMP.UnitClasses

namespace UMP.UnitClasses.Dir
open Finset
variable {V : Type} {d : Dir V} {i j : V}

def level (d : Dir V) (x : V) := Nat.log 2 (d.size (d.ptr x))

variable [Fintype V]

def bank (d : Dir V) := ∑ x, d.level x

theorem Good.bank_le (h : d.Good) {a : ℕ} (cap : Fintype.card V ≤ 2^a) :
    d.bank ≤ Fintype.card V * a := by
  have eq : (∑ _ : V, a) = Fintype.card V * a := by simp
  rw [← eq]
  refine sum_le_sum fun x _ => ?_
  have l : d.size (d.ptr x) ≤ 2^a := by
    rw [h.len]
    exact (h.nd _).length_le_card.trans cap
  exact (Nat.log_mono_right (b := 2) l).trans_eq (Nat.log_pow Nat.one_lt_two a)

variable [DecidableEq V]

omit [Fintype V] in
private theorem Good.move_level (h : d.Good) (le : d.size j ≤ d.size i) (t x : V) :
    d.level x + (if d.ptr x = j then 1 else 0) ≤ (d.move i j t).level x := by
  unfold level
  rw [h.move_ptr]
  by_cases eq : d.ptr x = j
  · have p := h.positive x
    rw [eq] at p
    simp only [eq,ite_true,move,Function.update_self]
    rw [← Nat.log_mul_base Nat.one_lt_two p.ne']
    exact Nat.log_mono_right (by omega)
  · simp only [eq,ite_false,Nat.add_zero,move]
    apply Nat.log_mono_right
    by_cases e : d.ptr x = i <;> simp [Function.update,e,eq]

private theorem Good.move_bank (h : d.Good) (le : d.size j ≤ d.size i) (t : V) :
    d.bank + d.size j ≤ (d.move i j t).bank := by
  have eq : univ.filter (fun x => d.ptr x = j) = (d.bag j).toFinset := by
    ext x
    simp [h.loc]
  have fee := sum_le_sum (s := (univ : Finset V)) (fun x _ => h.move_level le t x)
  rw [sum_add_distrib,← sum_filter,eq,sum_const,
    List.toFinset_card_of_nodup (h.nd j),← h.len] at fee
  simpa [bank] using fee

theorem Good.link_price (h : d.Good) (x y : V) :
    (d.link x y).2 + 16*d.bank ≤ 24 + 16*(d.link x y).1.bank := by
  dsimp only [Dir.link]
  split
  · dsimp only; omega
  · split
    · rename_i le
      have := h.move_bank le (d.name x)
      change 24+16*d.size (d.ptr x)+16*d.bank ≤
        24+16*(d.move (d.ptr y) (d.ptr x) (d.name x)).bank
      omega
    · rename_i gt
      have := h.move_bank (le_of_not_ge gt) (d.name x)
      change 24+16*d.size (d.ptr y)+16*d.bank ≤
        24+16*(d.move (d.ptr x) (d.ptr y) (d.name x)).bank
      omega

/-- The same block may be mentioned several times. -/
def fuse (b : V) : List V → Dir V → Dir V × ℕ
  | [],d => (d,1)
  | x::l,d =>
    let a := d.link b x
    let z := fuse b l a.1
    (z.1,a.2+4+z.2)

theorem Good.fuse (h : d.Good) (b : V) (l : List V) :
    let z := Dir.fuse b l d
    z.1.Good ∧ z.2 + 16*d.bank ≤ 1 + 28*l.length + 16*z.1.bank ∧
    ∀ y, z.1.name y = if ∃ x ∈ l, d.name y = d.name x then d.name b else d.name y := by
  induction l generalizing d with
  | nil => simp [Dir.fuse,h]
  | cons x l ih =>
    obtain ⟨ok,price,names⟩ := ih (h.link b x)
    refine ⟨ok,?_,?_⟩
    · have := h.link_price b x
      simp only [Dir.fuse,List.length_cons]
      omega
    · intro y
      simp only [Dir.fuse,names,h.link_name,List.mem_cons]
      by_cases same : d.name y = d.name b
      · simp [same]
      by_cases xy : d.name y = d.name x
      · simp [xy]
      have iff : (∃ z ∈ l, d.name y = if d.name z = d.name x then d.name b else d.name z) ↔
          ∃ z ∈ l, d.name y = d.name z := by
        exact exists_congr fun z => and_congr_right fun _ => by split <;> grind
      simp [xy,iff]

end UMP.UnitClasses.Dir

namespace UMP.UnitClasses
variable {V X : Type} [DecidableEq V] {m : ℕ}
    (key : V → Fin m)

def view (a : Vector X m) (x : V) : X := a[(key x).val]

theorem store (inj : Function.Injective key) (a : Vector X m) (i : V) (v : X) :
    view key (a.set (key i).val v) = Function.update (view key a) i v := by
  funext x
  by_cases e : x = i
  · subst i; simp [view]
  have ne : (key i).val ≠ (key x).val := fun h => e (inj (Fin.ext h)).symm
  simp [view,e,ne]

def scatter (key : V → Fin m) (i : V) :
    List V → Vector V m → Vector V m × ℕ
  | [],a => (a,1)
  | x::xs,a =>
    let t := scatter key i xs (a.set (key x).val i)
    (t.1,6+t.2)

theorem scatter_spec (inj : Function.Injective key) (a : Vector V m) (i : V) (l : List V) :
    view key (scatter key i l a).1 = Dir.assign i l (view key a) ∧
    (scatter key i l a).2 = 1+6*l.length := by
  induction l generalizing a with
  | nil => simp [scatter,Dir.assign]
  | cons x l ih =>
    simp only [scatter,Dir.assign,List.length_cons]
    obtain ⟨eq,fee⟩ := ih (a.set (key x).val i)
    rw [eq,store key inj,fee]
    exact ⟨rfl,by omega⟩

end UMP.UnitClasses
