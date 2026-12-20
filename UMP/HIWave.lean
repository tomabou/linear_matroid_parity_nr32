import UMP.HIRetainedStep

/-! # Replaying several disjoint gains on the same layer -/

namespace UMP.HI.Bulk
open Dictionary Config Cover Layers Finset Reverse
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s u v : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}


/-- A segment that does not change the distance, possibly empty. -/
inductive Chain (A : PairMatrix F r n) (j : ℕ) :
    UMP.Selection n → List (UMP.Selection n) → UMP.Selection n → Prop
  | nil {s : UMP.Selection n} (h : Ready A j s) : Chain A j s [] s
  | step {s v : UMP.Selection n} {l : List (UMP.Selection n)} {w : UMP.Selection n} (h : Ready A j s) (g : Gain A s v) (len : distance s v = 2*j+1)
      (next : Chain A j v l w) : Chain A j s (v :: l) w

variable {l : List (UMP.Selection n)}
omit [DecidableEq F] in
theorem Chain.segment (h : Chain A j s l v) : Segment A s j (l,v) := by
  induction h with
  | nil h => exact ⟨h,rfl,fun g => g⟩
  | @step s v l w rd g len _ ih =>
    refine ⟨ih.ready,?_,fun rest => .advance rd.1 (shortest rd g len) (ih.join rest)⟩
    have card : w.card = v.card + l.length := ih.count
    simp only [List.length_cons,card,g.2]
    omega

omit [DecidableEq F] in
theorem Chain.extend {m : ℕ} (h : Chain A j u l v)
    (p : Phase A s u m (2*j+1)) : Phase A s v (m+l.length) (2*j+1) := by
  induction h generalizing m with
  | nil => exact p
  | step _ g len _ ih =>
    rw [List.length_cons,show ∀ i, m + (i+1) = (m+1)+i from fun i => by omega]
    exact ih (consecutive p g len).2.1

omit [DecidableEq F] in
theorem Chain.distance_eq (h : Chain A j s l v) : distance s v = l.length * (2*j+1) := by
  cases h with
  | nil => simp [distance]
  | step rd g len next =>
    have p := Phase.openAt rd.1 (shortest rd g len)
    rw [len] at p
    have a := next.extend (consecutive p g len).2.1
    simpa only [List.length_cons,Nat.zero_add,Nat.add_comm 1] using a.exactDist

structure Wave (n : ℕ) where
  path : List (UMP.Selection n)
  last : UMP.Selection n
  cells : ℕ
  work : ℕ

def restAt (u : UMP.Selection n) : Wave n := ⟨[],u,0,0⟩

def Wave.record (w : Wave n) (l : List (UMP.Selection n)) (d : ℕ) : Wave n :=
  ⟨l ++ w.path,w.last,w.cells+1,w.work+d⟩

structure Valid (A : PairMatrix F r n) (j : ℕ) (u : UMP.Selection n)
    (m : ℕ) (w : Wave n) : Prop where
  steps : Chain A j u w.path w.last
  size : w.cells ≤ m
  bound : w.work ≤ w.cells * gaussianLimit r n

variable {m d : ℕ} {w : Wave n}
omit [DecidableEq F] in
theorem idle (rd : Ready A j u) : Valid A j u m (restAt u) :=
  ⟨.nil rd,Nat.zero_le _,Nat.zero_le _⟩

omit [DecidableEq F] in
theorem Valid.miss (a : Valid A j u m w) (cost : d ≤ gaussianLimit r n) :
    Valid A j u (m+1) (w.record [] d) :=
  ⟨a.steps,Nat.succ_le_succ a.size,(Nat.add_le_add a.bound cost).trans_eq (Nat.succ_mul _ _).symm⟩

omit [DecidableEq F] in
theorem Valid.take (a : Valid A j v m w) (rd : Ready A j u)
    (g : Gain A u v) (len : distance u v = 2*j+1) (cost : d ≤ gaussianLimit r n) :
    Valid A j u (m+1) (w.record [v] d) :=
  ⟨.step rd g len a.steps,Nat.succ_le_succ a.size,
    (Nat.add_le_add a.bound cost).trans_eq (Nat.succ_mul _ _).symm⟩

end UMP.HI.Bulk
