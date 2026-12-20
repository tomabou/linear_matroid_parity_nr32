import UMP.UnitSparse

/-!
# Sparse numerical columns with deterministic key order

Use one validated scratch directory for each column. The keys are
in reverse order of first writes. Repeated keys overwrite their payload
without introducing a second occurrence. Neither hashing a field value
nor walking a chain of collisions is required.
-/
namespace UMP
open UnitSearch

structure UnitColumn (F : Type) where
  store : Scratch ℕ (Option F)
  keys : List ℕ
  distinct : keys.Nodup
  present : ∀ i, i ∈ keys ↔ (store.get (fun _ => none) i).isSome = true

namespace UnitColumn
variable {F : Type} {m : UnitColumn F} {i a k : ℕ} {v : F}

def read (m : UnitColumn F) := m.store.get (fun _ => none)

instance : Membership ℕ (UnitColumn F) := ⟨fun m i => (read m i).isSome = true⟩
instance (m : UnitColumn F) (i : ℕ) : Decidable (i ∈ m) := inferInstanceAs
  (Decidable ((m.read i).isSome = true))
instance : GetElem? (UnitColumn F) ℕ F (fun m i => i ∈ m) where
  getElem m i h := (m.read i).get h
  getElem? m i := m.read i

instance : EmptyCollection (UnitColumn F) :=
  ⟨⟨Scratch.empty (fun _ => 0) (fun _ => none),[],List.nodup_nil,
    by simp [Scratch.empty_get]⟩⟩

theorem mem_keys : i ∈ m.keys ↔ i ∈ m := m.present i
theorem nodup_keys : m.keys.Nodup := m.distinct

@[simp] theorem getElem?_empty : (∅ : UnitColumn F)[i]? = none := rfl
@[simp] theorem not_mem_empty : i ∉ (∅ : UnitColumn F) := Bool.false_ne_true

theorem getElem?_eq_none (ne : i ∉ m) : m[i]? = none := by
  change ¬(m.read i).isSome = true at ne
  change m.read i = none
  cases e : m.read i <;> simp_all

def insert (m : UnitColumn F) (i : ℕ) (v : F) : UnitColumn F where
  store := m.store.write i (some v)
  keys := if i ∈ m then m.keys else i::m.keys
  distinct := by
    split
    · exact m.distinct
    · exact List.nodup_cons.mpr ⟨mt mem_keys.mp (by assumption),m.distinct⟩
  present j := by
    rw [Scratch.write_get]
    by_cases same : j = i
    · subst j
      by_cases h : i ∈ m <;> simp [h,mem_keys]
    · by_cases h : i ∈ m <;> simp [h,same,m.present]

@[simp] theorem getElem?_insert :
    (m.insert k v)[a]? = if k == a then some v else m[a]? := by
  change (m.store.write k (some v)).get (fun _ => none) a = if k == a then some v else m.read a
  rw [Scratch.write_get]
  by_cases h : k = a
  · simp [h]
  · simp [h,Ne.symm h,read]

def size (m : UnitColumn F) := m.keys.length

theorem length_keys : m.keys.length = m.size := rfl

@[simp] theorem keys_empty : (∅ : UnitColumn F).keys = [] := rfl

@[simp] theorem size_empty : (∅ : UnitColumn F).size = 0 := rfl

theorem size_insert : (m.insert i v).size = if i ∈ m then m.size else m.size+1 := by
  unfold size insert
  split <;> rfl

def insertMany (m : UnitColumn F) : List (ℕ × F) → UnitColumn F
  | [] => m
  | p :: l => (m.insert p.1 p.2).insertMany l

def ofList (l : List (ℕ × F)) := (∅ : UnitColumn F).insertMany l

variable {l : List (ℕ × F)}

@[simp] theorem insertMany_nil : m.insertMany [] = m := rfl
theorem insertMany_cons {p : ℕ × F} :
    m.insertMany (p::l) = (m.insert p.1 p.2).insertMany l := rfl

theorem ofList_eq_insertMany_empty : ofList l = (∅ : UnitColumn F).insertMany l := rfl

theorem size_ofList_le : (ofList l).size ≤ l.length := by
  suffices ∀ m : UnitColumn F, (m.insertMany l).size ≤ m.size+l.length by
    simpa [ofList] using this ∅
  intro m
  induction l generalizing m with
  | nil => simp
  | cons p l ih =>
    rw [insertMany_cons,List.length_cons]
    refine (ih _).trans ?_
    rw [size_insert]; split <;> omega

theorem outside (m : UnitColumn F) (no : a ∉ l.map Prod.fst) :
    (m.insertMany l)[a]? = m[a]? := by
  induction l generalizing m with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at no
    rw [insertMany_cons,ih _ no.2,getElem?_insert]
    simp [Ne.symm no.1]

theorem getElem?_ofList_of_contains_eq_false (no : (l.map Prod.fst).contains k = false) :
    (ofList l)[k]? = none := by
  rw [ofList,outside _ (by simpa using no)]
  rfl

theorem getElem?_ofList_of_mem (eq : (k == a) = true)
    (dist : l.Pairwise (fun p q => (p.1 == q.1) = false)) (mem : (k,v) ∈ l) :
    (ofList l)[a]? = some v := by
  obtain rfl := beq_iff_eq.mp eq
  suffices ∀ m : UnitColumn F, (m.insertMany l)[k]? = some v from this ∅
  intro m
  induction l generalizing m with
  | nil => simp at mem
  | cons p l ih =>
    obtain ⟨no,d⟩ := List.pairwise_cons.mp dist
    rw [insertMany_cons]
    rcases List.mem_cons.mp mem with h|h
    · subst p
      have n : k ∉ l.map Prod.fst := by
        intro e
        obtain ⟨q,m,e⟩ := List.mem_map.mp e
        exact (beq_eq_false_iff_ne.mp (no q m)) e.symm
      rw [outside _ n]
      simp
    · exact ih d h _

/-- One checked address, a packed write, the optional key link and
all counters take fewer than 48 scalar actions per input record. -/
def build (l : List (ℕ × F)) := (ofList l,12+48*l.length)

end UnitColumn
end UMP
