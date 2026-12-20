import UMP.SweepUpdate
import UMP.Main

/-!
# A deterministic unit phase using only numerical pivots

The executable phase stores the new table after a pivot and the surviving
row set. Its selection history coincides with that obtained by independent
tests of all linear relations, with the same tie order.
-/

namespace UMP.UnitPhase

open Augment Dictionary Finset

variable {F : Type} [Field F] {r n : ℕ} {A M : PairMatrix F r n}
    {s : Selection n} {Z : Finset (Fin r)} {i : Fin n}

def store (M : PairMatrix F r n) : PairMatrix F r n :=
  let table := Vector.ofFn fun x => Vector.ofFn fun j => (M x (j,false), M x (j,true))
  Matrix.of fun x j => if j.2 then table[x.val][j.1.val].2 else table[x.val][j.1.val].1

omit [Field F] in
theorem store_eq (M : PairMatrix F r n) : store M = M := by
  ext x j
  rcases j with ⟨j, b⟩
  cases b <;> simp [store]

structure Result (F : Type) (r n : ℕ) where
  path : List (Selection n)
  chosen : Selection n
  active : Finset (Fin r)
  table : PairMatrix F r n

variable [DecidableEq F]

def findPivot (M : PairMatrix F r n) (Z : Finset (Fin r)) (i : Fin n) :=
  detect Z (fun x => M x.val (i,false)) (fun x => M x.val (i,true))

theorem findPivot_spec {h : Completed A s Z} (v : Valid h M) (hi : i ∉ s) :
    match findPivot M Z i with
    | none => ¬Independent A (insert i s)
    | some (x,y) => Step h (insert i s) (drop Z x y) ∧ delta M i x.val y.val ≠ 0 := by
  unfold Valid at v
  have hs := Root.scan_spec (Z.attach.sort (· ≤ ·)) (by intro; simp)
    (fun x => M x.val (i,false)) (fun x => M x.val (i,true)) id
  change Root.ScanSpec _ _ _ (findPivot M Z i) at hs
  cases e : findPivot M Z i with
  | none =>
    rw [e] at hs
    intro ht
    obtain ⟨x,y,c⟩ := (unit_minor h hi).mp ht
    refine hs ⟨x,y,?_,by intro eq; change x = y at eq; subst y; exact c rfl⟩
    simpa only [Hit,Root.Cross,v] using c
  | some p =>
    rcases p with ⟨x,y⟩
    rw [e] at hs
    have hn : M x.val (i,false) * M y.val (i,true) ≠ M y.val (i,false) * M x.val (i,true) := hs.1
    refine ⟨hit_step h hi (x := x) (y := y) ?_, sub_ne_zero.mpr hn⟩
    simpa only [Hit, Root.Cross, v] using hn

def pivots : List (Fin n) → Selection n → Finset (Fin r) → PairMatrix F r n → Result F r n
  | [], s, Z, M => ⟨[], s, Z, M⟩
  | i :: xs, s, Z, M =>
    if i ∈ s then pivots xs s Z M
    else
      match findPivot M Z i with
      | none => pivots xs s Z M
      | some (x,y) =>
        let t := insert i s
        let rest := pivots xs t (drop Z x y) (store (update M i x.val y.val))
        {rest with path := t :: rest.path}

def numerical (A : PairMatrix F r n) :=
  pivots (List.finRange n) ∅ univ A

variable [Fintype F]

theorem pivots_spec (xs : List (Fin n)) {h : Completed A s Z} (v : Valid h M) :
    let z := pivots xs s Z M
    (z.path, z.chosen) = sweep A xs s ∧ ∃ g : Completed A z.chosen z.active, Valid g z.table := by
  induction xs generalizing s Z M with
  | nil => exact ⟨rfl,h,v⟩
  | cons i xs ih =>
    dsimp only
    rw [pivots, sweep]
    by_cases hi : i ∈ s
    · have hn : canAdd A s i ≠ true := fun he => (canAdd_iff.mp he).1 hi
      rw [ite_eq_left hi, ite_eq_right hn]
      exact ih v
    · rw [ite_eq_right hi]
      have hp := findPivot_spec v hi
      cases e : findPivot M Z i with
      | none =>
        rw [e] at hp
        have hn : canAdd A s i ≠ true := fun he => hp (canAdd_iff.mp he).2
        rw [ite_eq_right hn]
        exact ih v
      | some p =>
        rcases p with ⟨x,y⟩
        rw [e] at hp
        obtain ⟨hs,hn⟩ := hp
        rw [ite_eq_left (canAdd_iff.mpr ⟨hi,hs.gain.1⟩)]
        dsimp only
        rw [store_eq]
        obtain ⟨ht,hv⟩ := ih (update_valid v hn hs.next)
        refine ⟨?_,hv⟩
        exact congrArg (fun z : List (Selection n) × Selection n => (insert i s :: z.1,z.2)) ht

theorem numerical_spec (A : PairMatrix F r n) :
    let z := numerical A
    (z.path, z.chosen) = first A ∧ (∃ g : Completed A z.chosen z.active, Valid g z.table) ∧
      ∀ t, Gain A z.chosen t → 3 ≤ distance z.chosen t := by
  obtain ⟨eq,h⟩ := pivots_spec (List.finRange n) (start_valid A)
  refine ⟨eq,h,?_⟩
  have he : (numerical A).chosen = (first A).2 := congrArg Prod.snd eq
  rw [he]
  exact fun _ => blocked A

def accelerated (A : PairMatrix F r n) :=
  let x := numerical A
  let y := Batch.solveFrom (Reference.next A) (Batch.findAll A) (r/2+1) (r/2+1) x.chosen
  (x.path ++ y.1, y.2)

theorem accelerated_eq (A : PairMatrix F r n) : accelerated A = (history A, solve A) := by
  unfold accelerated history solve run
  rw [← (numerical_spec A).1]

theorem accelerated_optimal (A : PairMatrix F r n) : Optimal A (accelerated A).2 := by
  rw [accelerated_eq]
  exact deterministic_optimal A

end UMP.UnitPhase
