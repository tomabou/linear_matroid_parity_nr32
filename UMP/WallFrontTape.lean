import UMP.ShellBandProbeCheck
import UMP.ShellChainMinorAppend

/-! # Physical predecessors for the whole lower interval

The current front and all earlier predecessor lists are returned together.
A trace extracts record indices. Completeness is preserved even if two
different lists represent some of the same records.
-/
namespace UMP.Shell.Chain.Probe
open Sum
variable {F : Type} [Field F] [DecidableEq F] {I J : Type} [DecidableEq I]
    {M : Matrix (V I Bool) (V I Bool) F} {a : V I Bool → ℕ}
    {p h k f : ℕ} {x : V I Bool} {ids : ℕ → List (V I Bool)}

abbrev Links (I : Type) := List (V I Bool × V I Bool)
structure Tape (I : Type) where
  now : Links I
  past : List (Links I)

def forward (M : Matrix (V I Bool) (V I Bool) F) (a : V I Bool → ℕ)
    (ids : ℕ → List (V I Bool)) (p : ℕ) : ℕ → Tape I
  | 0 => ⟨[(anchor I,anchor I)],[]⟩
  | n+1 =>
    let old := forward M a ids p n
    let next := links (ids (p+n+1)) (old.now.map Prod.fst)
      fun x u => decide (a u = p+n ∧ M u (swap x) ≠ 0)
    ⟨next,old.now :: old.past⟩

def Tape.history (t : Tape I) := t.now :: t.past

omit [DecidableEq I] in
theorem forward_now (n : ℕ) :
    (forward M a ids p n).now = front M a swap ids p (anchor I) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [front,forward,ih]

omit [DecidableEq I] in
theorem forward_iff (all : ∀ b x, x ∈ ids b ↔ a x = b) (n : ℕ) (x : V I Bool) :
    x ∈ (forward M a ids p n).now.map Prod.fst ↔ Reach M a swap p (anchor I) (p+n) x := by
  rw [forward_now,front_spec all]

def slot : V I Bool → List I
  | inl i => [i]
  | inr (inl i) => [i]
  | inr (inr _) => []

def parent (l : Links I) (x : V I Bool) : V I Bool :=
  ((l.find? fun e => decide (e.1 = x)).getD (x,x)).2

def backtrack : List (Links I) → V I Bool → List I
  | [],_ => []
  | l::t,x => slot x ++ backtrack t (parent l x)

theorem parent_mem {l : Links I} (m : x ∈ l.map Prod.fst) : (x,parent l x) ∈ l := by
  unfold parent
  cases e : l.find? (fun y => decide (y.1 = x)) with
  | none =>
    obtain ⟨y,my,eq⟩ := List.mem_map.mp m
    exact ((List.find?_eq_none.mp e y my) (by simp [eq])).elim
  | some y =>
    have ok := List.find?_some e
    have eq : y.1 = x := of_decide_eq_true ok
    change (x,y.2) ∈ l
    rw [← eq]
    exact List.mem_of_find?_eq_some e

theorem parent_step {n : ℕ} (all : ∀ b x, x ∈ ids b ↔ a x = b)
    (m : x ∈ (forward M a ids p (n+1)).now.map Prod.fst) :
    let u := parent (forward M a ids p (n+1)).now x
    a x = p+n+1 ∧ u ∈ (forward M a ids p n).now.map Prod.fst ∧
    a u = p+n ∧ M u (swap x) ≠ 0 := by
  have q := parent_mem m
  rw [forward] at q ⊢
  obtain ⟨gx,mem,ok⟩ := links_spec q
  exact ⟨(all _ _).mp gx,mem,of_decide_eq_true ok⟩

omit [DecidableEq I] in
theorem slot_lift (q : J → I) (mem : ∀ i ∈ slot x, ∃ j, q j = i) :
    ∃ y : V J Bool, choose q id y = x := by
  rcases x with i|(i|b)
  · obtain ⟨j,rfl⟩ := mem i (by simp [slot])
    exact ⟨inl j,rfl⟩
  · obtain ⟨j,rfl⟩ := mem i (by simp [slot])
    exact ⟨inr (inl j),rfl⟩
  · exact ⟨inr (inr b),rfl⟩

omit [DecidableEq I] in
theorem choose_swap (q : J → I) (u : V J Bool) :
    choose q id (swap u) = swap (choose q id u) := by
  rcases u with i|(i|b) <;> rfl

theorem backtrack_in (all : ∀ b x, x ∈ ids b ↔ a x = b) (n : ℕ)
    (m : x ∈ (forward M a ids p n).now.map Prod.fst) (q : J → I)
    (cover : ∀ i ∈ backtrack (forward M a ids p n).history x, ∃ j, q j = i) :
    ∃ y : V J Bool, choose q id y = x ∧
      Reach (M.submatrix (choose q id) (choose q id)) (a ∘ choose q id)
        swap p (anchor J) (p+n) y := by
  induction n generalizing x with
  | zero =>
    have eq : x = anchor I := by simpa [forward] using m
    exact ⟨anchor J,eq.symm,.start⟩
  | succ n ih =>
    let l := (forward M a ids p (n+1)).now
    obtain ⟨gx,mem,gu,nz⟩ := parent_step all m
    change ∀ i ∈ slot x ++ backtrack (forward M a ids p n).history (parent l x),
      ∃ j, q j = i at cover
    obtain ⟨y,rfl⟩ := slot_lift (x := x) q (fun i mi => cover i (List.mem_append_left _ mi))
    obtain ⟨v,ev,path⟩ := ih mem (fun i mi => cover i (List.mem_append_right _ mi))
    refine ⟨y,rfl,.step path ?_ gx ?_⟩
    · rw [Function.comp_apply,ev]
      exact gu
    · rw [Matrix.submatrix_apply,choose_swap,ev]
      exact nz

theorem backtrack_length (all : ∀ b x, x ∈ ids b ↔ a x = b)
    (start : a (anchor I) = p) (below : p+k < a (test I))
    (m : x ∈ (forward M a ids p k).now.map Prod.fst) :
    (backtrack (forward M a ids p k).history x).length = k := by
  induction k generalizing x with
  | zero =>
    have eq : x = anchor I := by simpa [forward] using m
    rw [eq]
    rfl
  | succ k ih =>
    obtain ⟨gx,mem,_,_⟩ := parent_step all m
    have small := ih (by omega) mem
    have one : (slot x).length = 1 := by
      rcases x with i|(i|(_|_))
      · rfl
      · rfl
      · change a (anchor I) = _ at gx
        omega
      · change a (test I) = _ at gx
        omega
    change (slot x ++ backtrack (forward M a ids p k).history
      (parent (forward M a ids p (k+1)).now x)).length = _
    rw [List.length_append,one,small,Nat.add_comm]

omit [DecidableEq I] [DecidableEq F] in
theorem Reach.project {M' : Matrix (V J Bool) (V J Bool) F}
    {a' : V J Bool → ℕ} {y : V J Bool} (q : J → I)
    (sub : M.submatrix (choose q id) (choose q id) = M')
    (grades : a ∘ choose q id = a') (path : Reach M' a' swap p (anchor J) k y) :
    Reach M a swap p (anchor I) k (choose q id y) := by
  subst M' a'
  induction path with
  | start => exact .start
  | @step b u w _ gu gw nz ih =>
    refine .step ih gu gw ?_
    rwa [Matrix.submatrix_apply,choose_swap] at nz

end UMP.Shell.Chain.Probe

namespace UMP.Shell.Chain.Probe
variable {F : Type} [Field F] {I : Type} {p m : ℕ} {u : V I Bool}
    {a g : V I Bool → ℕ} {M : Matrix (V I Bool) (V I Bool) F}

/-- Move one path between two possible probe grades. -/
theorem Reach.move (path : Reach M a swap p (anchor _) m u)
    (off : ∀ i, i ≠ test I → a i = g i) (low : m < a (test I)) :
    Reach M g swap p (anchor _) m u := by
  induction path with
  | start => exact .start
  | @step b x y _ gx gy edge ih =>
    refine .step (ih (by omega)) ?_ ?_ edge
    · rw [← off x (by intro e; rw [e] at gx; omega),gx]
    · rw [← off y (by intro e; rw [e] at gy; omega),gy]

variable [DecidableEq F] {ids : ℕ → List (V I Bool)}

/-- The level at displacement k is read from the same accumulated list. -/
theorem history_drop {k l : ℕ} (kl : k ≤ l) :
    (forward M a ids p l).history.drop (l-k) = (forward M a ids p k).history := by
  induction l,kl using Nat.le_induction with
  | base => simp
  | succ l le ih =>
    rw [Nat.succ_sub le]
    exact ih

end UMP.Shell.Chain.Probe
