import UMP.RootOrder

/-!
# Resuming the three-cursor comparison on a failed child

During one comparison the numerical columns and active choice order stay
fixed. Alpha and gamma can each be computed just once. Beta stays on its
last hit and is tested again with current colors. Visits count inspected
choices, including all rechecks. They do not include child work.
-/

namespace UMP.Root.Cursor

variable {K R G : Type*} [Field K]

structure Position (R : Type*) where
  rest : List R
  visits : ℕ

/-- Stop *on* a hit. -/
def seek (p : R → Bool) : List R → Position R
  | [] => ⟨[],0⟩
  | i :: xs =>
    if p i then ⟨i :: xs,1⟩
    else
      let t := seek p xs
      ⟨t.rest,t.visits + 1⟩

theorem seek_first (p : R → Bool) (xs : List R) :
    (seek p xs).rest.head? = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : p i <;> simp [seek,h,ih]

theorem seek_bound (p : R → Bool) (xs : List R) :
    (seek p xs).visits + (seek p xs).rest.length ≤ xs.length + 1 ∧
    (seek p xs).visits ≤ xs.length := by
  induction xs with
  | nil => simp [seek]
  | cons i xs ih =>
    cases h : p i <;> simp [seek,h] <;> omega

/-- Every possible stricter test has the same first hit from this suffix. -/
def Ready (xs rest : List R) (p : R → Bool) : Prop :=
  ∀ q : R → Bool, (∀ i, q i = true → p i = true) → xs.find? q = rest.find? q

theorem ready_seek (p : R → Bool) (xs : List R) :
    Ready xs (seek p xs).rest p := by
  intro q sub
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : p i with
    | false =>
      have hq : q i ≠ true := fun hi => by rw [sub i hi] at h; contradiction
      simpa [seek,h,hq] using ih
    | true => simp [seek,h]

variable {xs rest : List R} {p q : R → Bool}

theorem Ready.next (h : Ready xs rest p) (sub : ∀ i, q i = true → p i = true) :
    Ready xs (seek p rest).rest q := by
  intro t ht
  exact (h t (fun i hit => sub i (ht i hit))).trans
    (ready_seek p rest t (fun i hit => sub i (ht i hit)))

variable [DecidableEq K] [DecidableEq G]

def beta (c d : R → K) (a : R) (color : R → G) (i : R) :=
  decide (Incident c d i ∧ color i ≠ color a)

/-- No restriction on which classes a recursive child merged. -/
theorem Ready.coarsen {color color' : R → G} {c d : R → K} {a : R}
    (h : Ready xs rest (beta c d a color))
    (coarser : ∀ i j, color i = color j → color' i = color' j) :
    Ready xs (seek (beta c d a color) rest).rest (beta c d a color') := by
  apply h.next
  intro i hi
  simp only [beta,decide_eq_true_eq] at hi ⊢
  exact ⟨hi.1,fun e => hi.2 (coarser _ _ e)⟩

theorem coarser_merge (color : R → G) (e f i j : R) (h : color i = color j) :
    merge color e f i = merge color e f j := by simp [merge,h]

def choose (c d : R → K) (color : R → G) (a : R) (b g : Option R) : Option (R × R) :=
  match b with
  | none => none
  | some y =>
    if Cross c d a y then some (a,y)
    else
      match g with
      | none => none
      | some z => if color a ≠ color z then some (a,z) else some (y,z)

theorem choose_eq_scan (c d : R → K) (color : R → G) {a : R}
    (ha : xs.find? (fun i => decide (Incident c d i)) = some a)
    (h : Ready xs rest (beta c d a color)) :
    choose c d color a (seek (beta c d a color) rest).rest.head?
      (xs.find? (fun i => decide (Cross c d a i))) = scan xs c d color := by
  rw [seek_first,← h _ (fun _ x => x),scan,ha]
  rfl

structure Result (R : Type*) where
  out : Option (R × R)
  visits : ℕ
  failures : ℕ

def loop (c d : R → K) (test : R → R → Bool) (a : R) (g : Option R) :
    ℕ → (R → G) → List R → Result R
  | 0, _, _ => ⟨none,0,0⟩
  | fuel+1, color, tail =>
    let s := seek (beta c d a color) tail
    match choose c d color a s.rest.head? g with
    | none => ⟨none,s.visits,0⟩
    | some (e,f) =>
      if test e f then ⟨some (e,f),s.visits,0⟩
      else
        let t := loop c d test a g fuel (merge color e f) s.rest
        ⟨t.out,s.visits+t.visits,t.failures+1⟩

theorem loop_eq (c d : R → K) (test : R → R → Bool) {a : R}
    (ha : xs.find? (fun i => decide (Incident c d i)) = some a)
    (fuel : ℕ) (color : R → G) (h : Ready xs rest (beta c d a color)) :
    (loop c d test a (xs.find? (fun i => decide (Cross c d a i))) fuel color rest).out =
      retry xs c d test fuel color := by
  induction fuel generalizing color rest with
  | zero => rfl
  | succ fuel ih =>
    rw [loop,retry]
    simp only [choose_eq_scan c d color ha h]
    cases scan xs c d color with
    | none => rfl
    | some pair =>
      obtain ⟨e,f⟩ := pair
      cases ht : test e f with
      | true => simp [ht]
      | false =>
        simpa [ht] using ih _ (h.coarsen (coarser_merge color e f))

theorem loop_bound (c d : R → K) (test : R → R → Bool) (a : R) (g : Option R)
    (fuel : ℕ) (color : R → G) (tail : List R) :
    let t := loop c d test a g fuel color tail
    t.visits ≤ tail.length + t.failures ∧ t.failures ≤ fuel := by
  induction fuel generalizing color tail with
  | zero => simp [loop]
  | succ fuel ih =>
    have h := seek_bound (beta c d a color) tail
    rw [loop]
    dsimp only
    split
    · dsimp
      omega
    · rename_i e f _
      split
      · dsimp
        omega
      · have t := ih (merge color e f) (seek (beta c d a color) tail).rest
        dsimp only at t ⊢
        omega

def run (xs : List R) (c d : R → K) (test : R → R → Bool) (fuel : ℕ)
    (color : R → G) : Result R :=
  let u := seek (fun i => decide (Incident c d i)) xs
  match u.rest.head? with
  | none => ⟨none,u.visits,0⟩
  | some a =>
    let v := seek (fun i => decide (Cross c d a i)) xs
    let t := loop c d test a v.rest.head? fuel color xs
    ⟨t.out,u.visits + v.visits + t.visits,t.failures⟩

theorem run_eq (xs : List R) (c d : R → K) (test : R → R → Bool) (fuel : ℕ)
    (color : R → G) : (run xs c d test fuel color).out = retry xs c d test fuel color := by
  rw [run]
  simp only [seek_first]
  cases ha : xs.find? (fun i => decide (Incident c d i)) with
  | none =>
    cases fuel with
    | zero => rfl
    | succ fuel => simp only [retry,scan,ha]
  | some a => exact loop_eq c d test ha fuel color (fun _ _ => rfl)

theorem run_bound (xs : List R) (c d : R → K) (test : R → R → Bool) (fuel : ℕ)
    (color : R → G) :
    let t := run xs c d test fuel color
    t.visits ≤ 3 * xs.length + t.failures ∧ t.failures ≤ fuel := by
  have h := (seek_bound (fun i => decide (Incident c d i)) xs).2
  rw [run]
  dsimp only
  split
  · dsimp
    omega
  · rename_i a _
    have hg := (seek_bound (fun i => decide (Cross c d a i)) xs).2
    have t := loop_bound c d test a (seek (fun i => decide (Cross c d a i)) xs).rest.head?
      fuel color xs
    dsimp only at t ⊢
    omega


open UMP.Profile

variable {S : Type*}

/-- The final colors certify both the order and their own soundness. A
successful retry need not respect the triangular bound with *old* colors. -/
theorem run_order [DecidableEq R] {c d : R → K} {test : R → R → Bool} {fuel : ℕ}
    {color : R → G} {e f : R} {row : R → S → K} (live : ∀ i, row i ≠ 0)
    (sound : Sound row color)
    (test_ok : ∀ i j, test i j = true ↔ Independent (row i) (row j))
    (out : (run xs c d test fuel color).out = some (e,f)) :
    Independent (row e) (row f) ∧ ∃ final : R → G, Sound row final ∧
      (∀ i j, color i = color j → final i = final j) ∧ OrderedPivot xs c d final e f := by
  rw [run_eq] at out
  induction fuel generalizing color with
  | zero => simp [retry] at out
  | succ fuel ih =>
    rw [retry] at out
    split at out
    · contradiction
    · rename_i i j hit
      split at out
      · rename_i yes
        cases out
        exact ⟨(test_ok _ _).mp yes,color,sound,fun _ _ h => h,scan_order hit⟩
      · rename_i no
        have fail : Parallel (row i) (row j) := by
          by_contra hn
          exact no ((test_ok _ _).mpr ((independent_iff _ _).mpr hn))
        obtain ⟨ind,final,valid,coarse,pivot⟩ := ih (merge_sound row color live sound fail) out
        exact ⟨ind,final,valid,fun i' j' he =>
          coarse _ _ (coarser_merge color i j i' j' he),pivot⟩

/-- Rows distinct in true input direction from both consumed inputs
keep a scanned zero prefix, even if the three-cursor search had to retry. -/
theorem run_zero_prefix [DecidableEq R] {c d : R → K} {test : R → R → Bool} {fuel : ℕ}
    {color : R → G} {e f : R} {row : R → S → K} (live : ∀ i, row i ≠ 0)
    (sound : Sound row color)
    (test_ok : ∀ i j, test i j = true ↔ Independent (row i) (row j))
    (out : (run xs c d test fuel color).out = some (e,f))
    {z : R → K} {cut : ℕ} (zero : ∀ j, xs.idxOf j < cut → z j = 0)
    {i : R} (he : Independent (row i) (row e)) (hf : Independent (row i) (row f))
    (hi : xs.idxOf i < cut) : eliminate2 c d e f z i = 0 := by
  obtain ⟨_,_,valid,_,pivot⟩ := run_order live sound test_ok out
  exact pivot.zero_prefix zero
    (fun eq => (independent_iff _ _).mp he (valid _ _ eq))
    (fun eq => (independent_iff _ _).mp hf (valid _ _ eq)) hi

/-- Completeness is inherited from the reference comparison. -/
theorem run_success_iff [Fintype R] (xs : List R) (covers : ∀ e, e ∈ xs)
    (row : R → S → K) (live : ∀ e, row e ≠ 0)
    (c d : R → K) (test : R → R → Bool)
    (test_ok : ∀ e f, test e f = true ↔ Independent (row e) (row f))
    (color : R → G) (sound : Sound row color) :
    (run xs c d test (numClasses color + 1) color).out.isSome = true ↔
    Independent (ray row c) (ray row d) := by
  rw [run_eq]
  exact retry_success_iff xs covers row live c d test test_ok color sound

end UMP.Root.Cursor
