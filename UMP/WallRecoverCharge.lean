import UMP.WallRecoverBuckets

/-! # Measured predecessor and successor searches

Each successful comparison and every failed comparison in a first-match
search contributes one to the counter. A backward comparison tests a
single two-row minor. No scalar-cost convention is imposed here. -/
namespace UMP.Shell.Chain.Probe.Packed

section
variable {X Y : Type} (ok : X → Y → Bool)

def first (x : X) : List Y → Option Y × ℕ
  | [] => (none,0)
  | y::ys => if ok x y then (some y,1) else
    let rest := first x ys
    (rest.1,rest.2+1)

theorem first_spec (x : X) (ys : List Y) :
    (first ok x ys).1 = ys.find? (ok x) ∧ (first ok x ys).2 ≤ ys.length := by
  induction ys with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons y ys ih =>
    by_cases h : ok x y = true
    · simp [first,h]
    · simp [first,h,ih.1,ih.2]

def seek (ys : List Y) : List X → List (X × Y) × ℕ
  | [] => ([],0)
  | x::xs =>
    let head := first ok x ys
    let tail := seek ys xs
    (match head.1 with
      | none => tail.1
      | some y => (x,y)::tail.1, head.2+tail.2)

theorem seek_spec (xs : List X) (ys : List Y) :
    (seek ok ys xs).1 = links xs ys ok ∧
    (seek ok ys xs).1.length ≤ xs.length ∧ (seek ok ys xs).2 ≤ xs.length*ys.length := by
  induction xs with
  | nil => simp [seek,links]
  | cons x xs ih =>
    obtain ⟨result,cost⟩ := first_spec ok x ys
    rw [seek]
    simp only [result,ih.1,List.length_cons,Nat.succ_mul]
    have len := ih.2.1
    rw [ih.1] at len
    simp only [links,List.filterMap_cons] at len ⊢
    cases ys.find? (ok x) <;> simp only [Option.map_none,Option.map_some,List.length_cons] <;>
      exact ⟨trivial,by omega,by omega⟩

end

variable {k h p : ℕ} {F : Type} [Field F] [DecidableEq F]
    (M : Matrix (Position k) (Position k) F) (a : Position k → ℕ)
    (ids : ℕ → List (Position k))

def ahead (p : ℕ) : ℕ → List (Position k × Position k) × ℕ
  | 0 => ([(anchor _,anchor _)],0)
  | n+1 =>
    let old := ahead p n
    let next := seek (fun x u => decide (a u = p+n ∧ M u (swap x) ≠ 0))
      (old.1.map Prod.fst) (ids (p+n+1))
    (next.1,old.2+next.2)

def behind (h : ℕ) :
    ℕ → List ((Position k × Position k) × (Position k × Position k)) × ℕ
  | 0 =>
    let xs := pairs (ids (h+1))
    ((xs.filter fun e => decide (swap e.1 = e.2)).map fun e => (e,e),xs.length)
  | n+1 =>
    let b := h-(n+1)
    let old := behind h n
    let next := seek (X := Position k × Position k) (Y := Position k × Position k)
      (fun e d => decide (a (swap e.1) = b+1 ∧ a (swap e.2) = b+1 ∧
        minor M (swap e.1) (swap e.2) d.1 d.2 ≠ 0))
      (old.1.map Prod.fst) (pairs (ids (2*h+1-b)))
    (next.1,old.2+next.2)

theorem ahead_spec (width : ∀ b, (ids b).length ≤ 2) (n : ℕ) :
    (ahead M a ids p n).1 = front M a swap ids p (anchor _) n ∧
    (ahead M a ids p n).1.length ≤ 2 ∧ (ahead M a ids p n).2 ≤ 4*n := by
  induction n with
  | zero => exact ⟨rfl,by simp [ahead],le_rfl⟩
  | succ n ih =>
    let old := ahead M a ids p n
    let test := fun x u => decide (a u = p+n ∧ M u (swap x) ≠ 0)
    obtain ⟨next,len,cost⟩ := seek_spec test (ids (p+n+1)) (old.1.map Prod.fst)
    have prev : (old.1.map Prod.fst).length ≤ 2 := by rw [List.length_map];exact ih.2.1
    have small := width (p+n+1)
    have paid := cost.trans (Nat.mul_le_mul small prev)
    rw [ahead,front]
    refine ⟨next.trans ?_,len.trans small,?_⟩
    · rw [← ih.1]
    · rw [Nat.mul_succ]
      exact Nat.add_le_add ih.2.2 paid

private theorem pair_bound {X : Type} (l : List X) (w : l.length ≤ 2) : (pairs l).length ≤ 4 := by
  rcases l with _|⟨x,_|⟨y,_|⟨z,zs⟩⟩⟩ <;> simp [pairs] at w ⊢

theorem behind_spec (width : ∀ b, (ids b).length ≤ 2) (n : ℕ) :
    (behind M a ids h n).1 = rear M a swap ids h n ∧
    (behind M a ids h n).1.length ≤ 4 ∧ (behind M a ids h n).2 ≤ 16*n+4 := by
  induction n with
  | zero =>
    have small := pair_bound _ (width (h+1))
    refine ⟨rfl,?_,small⟩
    simp only [behind,List.length_map]
    exact (List.length_filter_le _ _).trans small
  | succ n ih =>
    let b := h-(n+1)
    let old := behind M a ids h n
    let test := fun (e d : Position k × Position k) =>
      decide (a (swap e.1) = b+1 ∧ a (swap e.2) = b+1 ∧ minor M (swap e.1) (swap e.2) d.1 d.2 ≠ 0)
    obtain ⟨next,len,cost⟩ := seek_spec test (pairs (ids (2*h+1-b))) (old.1.map Prod.fst)
    have prev : (old.1.map Prod.fst).length ≤ 4 := by rw [List.length_map];exact ih.2.1
    have small := pair_bound _ (width (2*h+1-b))
    have paid := cost.trans (Nat.mul_le_mul small prev)
    rw [behind,rear]
    refine ⟨next.trans ?_,len.trans small,?_⟩
    · rw [← ih.1]
    · exact (Nat.add_le_add ih.2.2 paid).trans (by omega)

end UMP.Shell.Chain.Probe.Packed
