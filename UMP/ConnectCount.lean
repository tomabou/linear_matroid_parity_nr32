import UMP.ConnectEdit
import Mathlib.Data.Fintype.Prod

/-!
# Parallel records on a bounded vertex cover

The dictionary is a finite list with distinct keys, never a function
storing an update history. A parallel insertion or deletion only
updates the count. The forest changes on zero crossings alone.
Both the dictionary and the replacement candidate list are bounded
in terms of the size of the cover regardless of the multiplicities.
-/

namespace UMP.Connect
variable {V : Type} [DecidableEq V]

abbrev Table (V : Type) := List (Edge V × ℕ)

def get (e : Edge V) : Table V → ℕ
  | [] => 0
  | p :: t => if p.1 = e then p.2 else get e t

def clear (e : Edge V) (t : Table V) := t.filter fun p => p.1 != e

def put (e : Edge V) (n : ℕ) (t : Table V) : Table V :=
  let r := clear e t
  if n = 0 then r else (e,n) :: r

theorem get_clear (e v : Edge V) (t : Table V) :
    get v (clear e t) = if v = e then 0 else get v t := by
  induction t with
  | nil => simp [clear,get]
  | cons p t ih =>
    unfold clear at *
    rw [List.filter_cons]
    split <;> simp only [get,ih] <;> split_ifs <;> grind

theorem get_put (e v : Edge V) (n : ℕ) (t : Table V) :
    get v (put e n t) = if v = e then n else get v t := by
  dsimp only [put]
  split <;> simp only [get,get_clear] <;> split_ifs <;> grind

theorem keys_clear (e : Edge V) (t : Table V) :
    (clear e t).map Prod.fst = (t.map Prod.fst).filter (fun v => v != e) := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    unfold clear at *
    simp only [List.map_cons,List.filter_cons]
    split <;> simp [ih]

theorem keys_put (e : Edge V) (n : ℕ) {t : Table V} (ht : (t.map Prod.fst).Nodup) :
    ((put e n t).map Prod.fst).Nodup := by
  have h : ((clear e t).map Prod.fst).Nodup := by
    rw [keys_clear]
    exact ht.filter _
  dsimp only [put]
  split
  · exact h
  · rw [List.map_cons,List.nodup_cons]
    exact ⟨by simp [keys_clear],h⟩

structure Index (V : Type) where
  dict : Table V
  view : State V

def Index.count (s : Index V) (e : Edge V) := get e s.dict

structure Correct (s : Index V) : Prop where
  keys : (s.dict.map Prod.fst).Nodup
  valid : Valid s.view
  represents : ∀ e, s.view.edges.count e = min 1 (s.count e)

def zero (V : Type) : Index V := ⟨[],empty V⟩

theorem zero_correct : Correct (zero V) :=
  ⟨.nil,empty_valid,fun _ => rfl⟩

def Index.set (s : Index V) (e : Edge V) (n : ℕ) : Index V :=
  let before := s.count e
  let view :=
    if before = 0 then
      if n = 0 then s.view else add s.view e
    else
      if n = 0 then drop s.view e else s.view
  ⟨put e n s.dict,view⟩

variable {s : Index V}

theorem Index.set_count (s : Index V) (e v : Edge V) (n : ℕ) :
    (s.set e n).count v = if v = e then n else s.count v :=
  get_put _ _ _ _

theorem Correct.set (h : Correct s) (e : Edge V) (n : ℕ) : Correct (s.set e n) := by
  refine ⟨keys_put _ _ h.keys,?_,?_⟩
  · dsimp only [Index.set]
    split_ifs
    · exact h.valid
    · exact h.valid.add _
    · exact h.valid.drop _
    · exact h.valid
  · intro v
    rw [Index.set_count]
    dsimp only [Index.set]
    split_ifs <;>
      simp only [(add_edges _ _).count_eq,(drop_edges _ _).count_eq,List.count_cons,
        List.count_erase,h.represents,beq_iff_eq] <;> grind

theorem Index.no_exchange (s : Index V) {e : Edge V} {n : ℕ}
    (h : s.count e = 0 ↔ n = 0) : (s.set e n).view = s.view := by
  dsimp only [Index.set]
  split_ifs <;> grind

theorem Correct.present (h : Correct s) (e : Edge V) : e ∈ s.view.edges ↔ 0 < s.count e := by
  rw [← List.count_pos_iff,h.represents]
  omega

theorem Correct.space [Fintype V] (h : Correct s) :
    s.dict.length ≤ Fintype.card V * Fintype.card V ∧
    s.view.edges.length ≤ Fintype.card V * Fintype.card V ∧
    s.view.tree.length ≤ Fintype.card V := by
  have hd : s.view.edges.Nodup :=
    List.nodup_iff_count_le_one.mpr fun e => (h.represents e).trans_le (min_le_left _ _)
  refine ⟨?_,?_,h.valid.tree_le⟩
  · simpa [Edge] using h.keys.length_le_card
  · simpa [Edge] using hd.length_le_card

end UMP.Connect
