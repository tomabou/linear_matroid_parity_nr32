import UMP.CoverTest
import UMP.TwoSatDefs

/-!
# Searching for one guarding endpoint per selected pair

The Boolean variable for i chooses one of its two rows. For each input
pair j there is also a Boolean variable for every possible row vector in
F², indicating visibility outside the chosen rows. Two visible row vectors
with a nonzero alternating product contradict each other. Encoding the
vectors instead of the row indices gives a linear number of clauses for
each j over a fixed field.
-/

namespace UMP.Cover.Binary
open Augment Dictionary TwoSat Finset

abbrev Var (F : Type) (n : ℕ) := Fin n ⊕ (Fin n × F × F)
abbrev Row (F : Type) := F × F

variable {F : Type} {r n q : ℕ} {s : Selection n} {Z : Finset (Fin r)}
abbrev Data (F : Type) (s : Selection n) (Z : Finset (Fin r)) :=
  Matrix (Index s Z) (Fin n × Bool) F

def rows (s : Selection n) (Z : Finset (Fin r)) : List (Index s Z) :=
  (((s.attach.sort (· ≤ ·)) ×ˢ [false,true]).map Sum.inl) ++
  ((Z.attach.sort (· ≤ ·)).map Sum.inr)

theorem rows_full (x : Index s Z) : x ∈ rows s Z := by
  rcases x with ⟨u,b⟩|z
  · cases b <;> simp [rows]
  · simp [rows]

theorem rows_length (s : Selection n) (Z : Finset (Fin r)) :
    (rows s Z).length = 2*s.card + Z.card := by
  rw [rows,List.length_append,List.length_map,List.length_map,List.length_product]
  simp [Nat.mul_comm]

def values (e : F ≃ Fin q) : List (Row F) :=
  let xs := (List.finRange q).map e.symm
  xs ×ˢ xs

theorem values_full (e : F ≃ Fin q) (x : Row F) : x ∈ values e := by
  rcases x with ⟨u,v⟩
  simp [values]
  exact ⟨⟨e u,e.symm_apply_apply _⟩,⟨e v,e.symm_apply_apply _⟩⟩

theorem values_length (e : F ≃ Fin q) : (values e).length = q*q := by
  dsimp only [values]
  rw [List.length_product]
  simp

def sample (M : Data F s Z) (j : Fin n) (x : Index s Z) : Row F :=
  (M x (j,false), M x (j,true))

def notice (M : Data F s Z) (j : Fin n) (x : Index s Z) : Clause (Var F n) :=
  let m : Lit (Var F n) := (.inr (j,sample M j x),true)
  match x with
  | .inl (i,b) => ((.inl i.val,b),m)
  | .inr _ => (m,m)

def chosen (f : Var F n → Bool) (i : Fin n) := f (.inl i)

theorem forced {M : Data F s Z} {j : Fin n} {f : Var F n → Bool}
    (h : ∀ x, Holds f (notice M j x)) (z : ↥s ⊕ ↥Z) :
    f (.inr (j,sample M j (outside (chosen f) z))) = true := by
  rcases z with i|u
  · have hi := h (.inl (i,!(chosen f i.val)))
    exact hi.resolve_left (by change chosen f i.val ≠ !(chosen f i.val); simp)
  · have hu := h (.inr u)
    exact hu.elim id id

variable [Field F] [DecidableEq F]

def incompatible (v w : Row F) : Prop := v.1 * w.2 ≠ w.1 * v.2
instance (v w : Row F) : Decidable (incompatible v w) := by
  unfold incompatible
  infer_instance

def forbid (j : Fin n) (p : Row F × Row F) : Clause (Var F n) :=
  ((.inr (j,p.1),false),(.inr (j,p.2),false))

def conflicts (e : F ≃ Fin q) :=
  ((values e) ×ˢ (values e)).filter fun p => decide (incompatible p.1 p.2)

theorem mem_conflicts (e : F ≃ Fin q) (v w : Row F) :
    (v,w) ∈ conflicts e ↔ incompatible v w := by
  simp [conflicts,values_full]

def clauses (e : F ≃ Fin q) (M : Data F s Z) : List (Clause (Var F n)) :=
  (List.finRange n).flatMap fun j =>
    (rows s Z).map (notice M j) ++ (conflicts e).map (forbid j)

theorem sat_iff (e : F ≃ Fin q) (M : Data F s Z) (f : Var F n → Bool) :
    Sat (clauses e M) f ↔
      (∀ j x, Holds f (notice M j x)) ∧
      (∀ j v w, incompatible v w → f (.inr (j,v)) = false ∨ f (.inr (j,w)) = false) := by
  constructor
  · intro h
    constructor
    · exact fun j x => h _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,
        List.mem_append_left _ (List.mem_map.mpr ⟨x,rows_full x,rfl⟩)⟩)
    · exact fun j v w hv => h (forbid j (v,w)) (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,
        List.mem_append_right _ (List.mem_map.mpr ⟨(v,w),(mem_conflicts e v w).mpr hv,rfl⟩)⟩)
  · rintro ⟨hn,hc⟩ c h
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp hj with h|h
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      exact hn _ _
    · obtain ⟨⟨v,w⟩,hp,rfl⟩ := List.mem_map.mp h
      exact hc j v w ((mem_conflicts e v w).mp hp)

variable {A : PairMatrix F r n}

theorem sound (e : F ≃ Fin q) (h : Completed A s Z) {f : Var F n → Bool}
    (hs : Sat (clauses e (fundamental h)) f) :
    ∀ j, Hits A (guard A s (chosen f)) j := by
  obtain ⟨hn,hc⟩ := (sat_iff _ _ _).mp hs
  intro j
  apply (hits_iff h _ j).mpr
  intro x y bad
  let v := fun z => sample (fundamental h) j (outside (chosen f) z)
  have a : f (.inr (j,v x)) = true := forced (hn j) x
  have b : f (.inr (j,v y)) = true := forced (hn j) y
  have hh := hc j (v x) (v y) bad
  simp [a,b] at hh

def assignment (M : Data F s Z) (side : Fin n → Bool) : Var F n → Bool
  | .inl i => side i
  | .inr (j,v) => (order s Z).any fun x => decide (sample M j (outside side x) = v)

omit [Field F] in
theorem assigned (M : Data F s Z) (side : Fin n → Bool) (j : Fin n) (v : Row F) :
    assignment M side (.inr (j,v)) = true ↔ ∃ x, sample M j (outside side x) = v := by
  simp [assignment,order_full]

theorem complete (e : F ≃ Fin q) (h : Completed A s Z) {side : Fin n → Bool}
    (hc : ∀ j, Hits A (guard A s side) j) :
    Sat (clauses e (fundamental h)) (assignment (fundamental h) side) := by
  rw [sat_iff]
  constructor
  · intro j x
    rcases x with ⟨i,b⟩|z
    · by_cases hb : side i.val = b
      · exact Or.inl hb
      · right
        apply (assigned _ _ _ _).mpr
        refine ⟨.inl i,?_⟩
        have hx : (!side i.val) = b := by cases he : side i.val <;> cases b <;> simp_all
        simp [outside,hx]
    · exact Or.inl ((assigned _ _ _ _).mpr ⟨.inr z,rfl⟩)
  · intro j v w hv
    by_contra! hh
    obtain ⟨x,rfl⟩ := (assigned _ _ _ v).mp (by simpa using hh.1)
    obtain ⟨y,rfl⟩ := (assigned _ _ _ w).mp (by simpa using hh.2)
    exact (hits_iff h side j).mp (hc j) x y hv

theorem length_le (e : F ≃ Fin q) (h : Completed A s Z) :
    (clauses e (fundamental h)).length ≤ n * (r + (q*q)*(q*q)) := by
  have hi : (conflicts e).length ≤ (q*q)*(q*q) := by
    unfold conflicts
    exact (List.length_filter_le _ _).trans (by rw [List.length_product,values_length])
  have hl (xs : List (Fin n)) :
      (xs.flatMap fun j =>
        (rows s Z).map (notice (fundamental h) j) ++ (conflicts e).map (forbid j)).length ≤
        xs.length * (r + (q*q)*(q*q)) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_append,
        List.length_map, List.length_map, rows_length, h.2, List.length_cons, Nat.succ_mul]
      omega
  simpa only [clauses,List.length_finRange] using hl (List.finRange n)

end UMP.Cover.Binary
