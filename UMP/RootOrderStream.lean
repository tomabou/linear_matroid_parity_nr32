import UMP.RootOrderCursor

/-!
# Persistent first-nonzero probes on a fixed order of physical choices

The compared rows may be an active subsequence of the full order.
Masked-out entries in the probed column are zero. We never reset its
cursor, even after a successful hit. We count the actual probes, separately
from constructing elimination data or obtaining one scalar from a buffer.
-/

namespace UMP.Root.Cursor

variable {R K G : Type*} [Field K]

inductive Action (R K : Type*)
  | probe
  | retire (keep : R → Bool)
  | pivot (c d : R → K) (e f : R) (keep : R → Bool)

def masked (keep : R → Bool) (z : R → K) (i : R) : K :=
  if keep i then z i else 0

/-- Only per-pivot certificates are needed. Colors and active sets are
ghost data here, and may differ for different pivots. -/
def Good [DecidableEq R] (G : Type*) (xs : List R) : Action R K → Prop
  | .pivot c d e f keep => ∃ active : R → Bool, ∃ color : R → G,
    OrderedPivot (xs.filter active) c d color e f ∧
      ∀ i, keep i = true → active i = true ∧ color i ≠ color e ∧ color i ≠ color f
  | _ => True

def Gap (xs rest : List R) (z : R → K) : Prop :=
  ∃ front, xs = front ++ rest ∧ ∀ i ∈ front, z i = 0

variable {xs rest : List R} {z c d : R → K} {e f : R} {keep : R → Bool}

theorem Gap.retire (h : Gap xs rest z) (keep : R → Bool) :
    Gap xs rest (masked keep z) := by
  obtain ⟨front,eq,hz⟩ := h
  exact ⟨front,eq,fun i hi => by simp [masked,hz i hi]⟩

variable [DecidableEq K]

def nz (z : R → K) (i : R) := decide (z i ≠ 0)

theorem Gap.hit (h : Gap xs rest z) :
    (seek (nz z) rest).rest.head? = xs.find? (nz z) := by
  obtain ⟨front,eq,hz⟩ := h
  have miss : front.find? (nz z) = none :=
    List.find?_eq_none.mpr fun i hi => by simp [nz,hz i hi]
  rw [seek_first,eq,List.find?_append,miss]
  rfl

theorem Gap.advance (h : Gap xs rest z) :
    Gap xs (seek (nz z) rest).rest z := by
  obtain ⟨front,eq,hz⟩ := h
  induction rest generalizing front with
  | nil => exact ⟨front,eq,hz⟩
  | cons i tail ih =>
    cases h : nz z i with
    | true =>
      simp only [seek,h,↓reduceIte]
      exact ⟨front,eq,hz⟩
    | false =>
      have hi : z i = 0 := by simpa [nz] using h
      simp only [seek,h,Bool.false_eq_true,↓reduceIte]
      apply ih (front ++ [i])
      · simpa using eq
      · intro j hj
        rcases List.mem_append.mp hj with h' | h'
        · exact hz _ h'
        · rwa [List.mem_singleton.mp h']

/-- Reference result using a fresh full scan at every request. -/
def full (xs : List R) (z : R → K) : List (Action R K) → List (Option R)
  | [] => []
  | .probe :: tail => xs.find? (nz z) :: full xs z tail
  | .retire k :: tail => full xs (masked k z) tail
  | .pivot x y i j k :: tail => full xs (masked k (eliminate2 x y i j z)) tail

/-- The cursor is advanced only on a probe, and no update rewinds it. -/
def stream (rest : List R) (z : R → K) : List (Action R K) → List (Option R) × ℕ
  | [] => ([],0)
  | .probe :: tail =>
    let s := seek (nz z) rest
    let t := stream s.rest z tail
    (s.rest.head? :: t.1,s.visits + t.2)
  | .retire k :: tail => stream rest (masked k z) tail
  | .pivot x y i j k :: tail => stream rest (masked k (eliminate2 x y i j z)) tail

/-- At most one recheck per probe, plus the original list length. -/
theorem stream_bound (rest : List R) (z : R → K) (acts : List (Action R K)) :
    (stream rest z acts).2 ≤ rest.length + (stream rest z acts).1.length := by
  induction acts generalizing rest z with
  | nil => simp [stream]
  | cons a tail ih =>
    cases a with
    | probe =>
      have h := (seek_bound (nz z) rest).1
      have k := ih (seek (nz z) rest).rest z
      simp only [stream,List.length_cons]
      omega
    | retire k => exact ih rest (masked k z)
    | pivot x y i j k => exact ih rest (masked k (eliminate2 x y i j z))


variable [DecidableEq R]

omit [DecidableEq K] in
theorem Gap.pivot (h : Gap xs rest z)
    (ok : Good G xs (.pivot c d e f keep)) :
    Gap xs rest (masked keep (eliminate2 c d e f z)) := by
  obtain ⟨front,rfl,hz⟩ := h
  obtain ⟨active,color,ord,survive⟩ := ok
  rw [List.filter_append] at ord
  refine ⟨front,rfl,?_⟩
  intro i hi
  unfold masked
  split
  · rename_i hk
    obtain ⟨act,he,hf⟩ := survive i hk
    have mem : i ∈ front.filter active := List.mem_filter.mpr ⟨hi,act⟩
    apply ord.zero_prefix (cut := (front.filter active).length) _ he hf
    · rw [List.idxOf_append_of_mem mem]
      exact List.idxOf_lt_length_of_mem mem
    · intro j lt
      by_cases hj : j ∈ front.filter active
      · exact hz j (List.mem_filter.mp hj).1
      rw [List.idxOf_append_of_notMem hj] at lt
      omega
  · rfl

theorem stream_eq {acts : List (Action R K)}
    (h : Gap xs rest z) (valid : ∀ a ∈ acts, Good G xs a) :
    (stream rest z acts).1 = full xs z acts := by
  induction acts generalizing rest z with
  | nil => rfl
  | cons a tail ih =>
    have ok := valid a List.mem_cons_self
    have tail_ok : ∀ x ∈ tail, Good G xs x := fun x hx => valid _ (List.mem_cons_of_mem _ hx)
    cases a with
    | probe =>
      simp only [stream,full,h.hit,ih h.advance tail_ok]
    | retire k => exact ih (h.retire k) tail_ok
    | pivot x y i j k => exact ih (h.pivot ok) tail_ok

/-- A single execution gives the same answers as a sequence of full
rescans, with linear visits including unsuccessful probes. -/
theorem stream_spec (z : R → K) {acts : List (Action R K)}
    (valid : ∀ a ∈ acts, Good G xs a) :
    (stream xs z acts).1 = full xs z acts ∧
    (stream xs z acts).2 ≤ xs.length + (stream xs z acts).1.length :=
  ⟨stream_eq ⟨[],rfl,by simp⟩ valid,stream_bound _ _ _⟩

end UMP.Root.Cursor
