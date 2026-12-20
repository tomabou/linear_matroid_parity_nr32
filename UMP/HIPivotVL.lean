import UMP.HIPivotLevel

/-!
# VL, the lists of active labels

A batch is already in the order prescribed by the labeler. Filter
out the retired vertex and the tip before supplying the batch.
Appending filters by the computed path level and does not move old
slots. We prove the order, disjointness, and table-size facts used
by the scan.
-/

namespace UMP.HI

structure VL (V : Type) where
  bucket : ℕ → List V

namespace VL

variable {V : Type} {v : VL V} {p i q j : ℕ} {x y : V}
  {xs : List V} {lev : V → ℕ} {base : V → Bool}

def init (roots : List V) : VL V := ⟨fun p => if p = 0 then roots else []⟩

def read (v : VL V) (p i : ℕ) := (v.bucket p)[i]?

def size (v : VL V) (p : ℕ) := (v.bucket p).length

def push (v : VL V) (xs : List V) (lev : V → ℕ) : VL V :=
  ⟨fun p => v.bucket p ++ xs.filter (fun x => lev x == p)⟩

def assign (v : VL V) (xs : List V) (real : V → Bool) (paths : V → List V) :=
  v.push xs fun x => Path.level real (paths x)

theorem mem_push : x ∈ (v.push xs lev).bucket p ↔
    x ∈ v.bucket p ∨ x ∈ xs ∧ lev x = p := by
  simp [push]

theorem bound (h : v.read p i = some x) : i < v.size p :=
  (List.getElem?_eq_some_iff.mp h).choose

theorem member (h : v.read p i = some x) : x ∈ v.bucket p :=
  List.mem_of_getElem? h

theorem vacant (h : v.size p ≤ i) : v.read p i = none := List.getElem?_eq_none h

theorem mono : v.size p ≤ (v.push xs lev).size p := by
  simp [size,push]

theorem old (hi : i < v.size p) : (v.push xs lev).read p i = v.read p i :=
  List.getElem?_append_left hi

theorem copy (h : v.read p i = some x) : (v.push xs lev).read p i = some x :=
  (old (bound h)).trans h

theorem tail (h : (v.push xs lev).read p i = some x) (hi : v.size p ≤ i) :
    x ∈ xs ∧ lev x = p := by
  unfold read push at h
  rw [List.getElem?_append_right hi] at h
  simpa only [List.mem_filter,beq_iff_eq] using List.mem_of_getElem? h

theorem origin (h : (v.push xs lev).read p i = some x) :
    v.read p i = some x ∨ (v.size p ≤ i ∧ x ∈ xs ∧ lev x = p) := by
  by_cases hi : i < v.size p
  · exact .inl ((old hi).symm.trans h)
  exact .inr ⟨le_of_not_gt hi,tail h (le_of_not_gt hi)⟩

/-- A real slot for each inserted vertex, in its designated list. -/
theorem present (h : x ∈ xs) : ∃ i, (v.push xs lev).read (lev x) i = some x :=
  List.mem_iff_getElem?.mp (mem_push.mpr (.inr ⟨h,rfl⟩))

/-- Global uniqueness of slots, including across different levels. -/
structure Good (v : VL V) (base : V → Bool) : Prop where
  nodup : ∀ p, (v.bucket p).Nodup
  unique : ∀ p q x, x ∈ v.bucket p → x ∈ v.bucket q → p = q
  side : ∀ p x, x ∈ v.bucket p → (base x = true ↔ p%2 = 0)

theorem Good.init (nd : xs.Nodup) (rows : ∀ x ∈ xs, base x = true) :
    (VL.init xs).Good base := by
  constructor
  · intro p
    by_cases h : p = 0 <;> simp [VL.init,h,nd]
  · intro p q x hp hq
    by_cases a : p = 0 <;> by_cases b : q = 0 <;> simp_all [VL.init]
  · intro p x hp
    by_cases h : p = 0
    · subst p
      simpa using rows x (by simpa [VL.init] using hp)
    · simp [VL.init,h] at hp

theorem Good.injective (g : v.Good base) (a : v.read p i = some x) (b : v.read q j = some x) :
    p = q ∧ i = j := by
  have eq := g.unique p q x (member a) (member b)
  subst q
  exact ⟨rfl,(List.Nodup.getElem?_inj (bound a) (g.nodup p)).mp (a.trans b.symm)⟩

theorem Good.cap [Fintype V] (g : v.Good base) : v.size p ≤ Fintype.card V :=
  (g.nodup p).length_le_card

theorem Good.push (g : v.Good base) (nd : xs.Nodup)
    (fresh : ∀ p x, x ∈ v.bucket p → x ∉ xs)
    (side : ∀ x ∈ xs, base x = true ↔ lev x % 2 = 0) :
    (v.push xs lev).Good base := by
  constructor
  · intro p
    refine List.nodup_append.mpr ⟨g.nodup p,nd.filter _,?_⟩
    rintro x hx y hy rfl
    exact fresh _ _ hx (List.mem_filter.mp hy).1
  · intro p q x hp hq
    rcases mem_push.mp hp with a | ⟨a,ha⟩ <;> rcases mem_push.mp hq with b | ⟨b,hb⟩
    · exact g.unique p q x a b
    · exact (fresh p x a b).elim
    · exact (fresh q x b a).elim
    · exact ha.symm.trans hb
  · intro p x hp
    rcases mem_push.mp hp with a | ⟨a,ha⟩
    · exact g.side _ _ a
    · rw [← ha]
      exact side x a

end VL

namespace Model

variable {S V F : Type} [Field F] {m : Model S V} {s t : S} {base : V → Bool}
  {A : V → V → F} {new : V → Prop} {xs : List V} {lev : V → ℕ} {v : VL V}
  {p i q j : ℕ} {x y : V}

/-- Compatibility with a model that reads VL directly. The predicate
new can also include vertices deliberately omitted from VL. -/
structure Append (m : Model S V) (s t : S) (new : V → Prop)
    (v : VL V) (xs : List V) (lev : V → ℕ) : Prop where
  before : m.vl s = v.read
  after : m.vl t = (v.push xs lev).read
  old : ∀ p x, x ∈ v.bucket p → ¬new x
  batch : ∀ x ∈ xs, new x

theorem Append.at_end (a : m.Append s t new v xs lev) (slot : m.vl t p i = some x)
    (nx : new x) : v.size p ≤ i ∧ x ∈ xs ∧ lev x = p := by
  rw [a.after] at slot
  exact (VL.origin slot).resolve_left fun h => a.old _ _ (VL.member h) nx

theorem Append.later (a : m.Append s t new v xs lev) (slot : m.vl s p i = some x)
    (next : m.vl t p j = some y) (ny : new y) : i < j := by
  rw [a.before] at slot
  exact (VL.bound slot).trans_le (a.at_end next ny).1

theorem Append.slots (a : m.Append s t new v xs lev)
    (old : ∀ x y, m.edge s x y = true ↔ Adj A x y)
    (unseen : ∀ y, m.unseen t y = true → m.unseen s y = true)
    (apart : ∀ x y, m.separate t x y = true → m.separate s x y = true) :
    m.Slots s t A new := by
  refine ⟨old,?_,?_,unseen,apart⟩
  · intro p i x hx nx
    rw [a.after] at hx
    rw [a.before]
    exact (VL.origin hx).resolve_right fun h => nx (a.batch _ h.2.1)
  · intro p i x y hx hy
    rw [a.after] at hy
    rw [a.before] at hx
    exact Option.some.inj ((VL.copy hx).symm.trans hy)

theorem Append.good (a : m.Append s t new v xs lev) (g : v.Good base) (nd : xs.Nodup)
    (side : ∀ x ∈ xs, base x = true ↔ lev x % 2 = 0) : (v.push xs lev).Good base :=
  g.push nd (fun p x hx h => a.old p x hx (a.batch x h)) side

theorem Bins.of_table [Fintype V] (read : m.vl t = v.read) (g : v.Good base)
    (width : Fintype.card V ≤ m.width) (input : ∀ j y, m.input j = some y → j < m.inputs) :
    m.Bins t base := by
  refine ⟨?_,input,?_⟩
  · intro p i x hx
    rw [read] at hx
    exact (VL.bound hx).trans_le (g.cap.trans width)
  · intro p i x hx
    rw [read] at hx
    exact g.side _ _ (VL.member hx)

end Model
end UMP.HI
