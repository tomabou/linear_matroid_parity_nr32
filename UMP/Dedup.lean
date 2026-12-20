import UMP.DedupCore
import UMP.DedupTrie

/-!
# Ordered-pair preprocessing on UMP inputs

The alphabet encoding is an input-independent bijection of the fixed
field with Fin q. Constructing the representatives, restricting the matrix
and lifting a selection do not require classical choice. The bounds count
visits and writes in the trie model of DedupTrie plus explicit input,
representative, matrix-copy and output sizes.
-/

namespace UMP.Dedup

variable {F : Type} {r n q : ℕ}

/-- Traverse all of the first column, then all of the second. -/
def positions (r : ℕ) : List (Fin r × Bool) :=
  (List.finRange r).map (fun i => (i, false)) ++
    (List.finRange r).map (fun i => (i, true))

theorem length_positions : (positions r).length = 2 * r := by
  simp [positions, two_mul]

theorem mem_positions (p : Fin r × Bool) : p ∈ positions r := by
  rcases p with ⟨i, _ | _⟩ <;> simp [positions, List.mem_finRange]

/-- Materialize representatives in a table before using the label map. -/
def repMap {α : Type} (xs : List α) : Fin xs.length → α :=
  let a := xs.toArray
  fun i => a[i.val]'(by simp [a])

theorem repMap_eq {α : Type} (xs : List α) : repMap xs = xs.get := by
  funext i
  simp [repMap]

variable (σ : F ≃ Fin q) (A : PairMatrix F r n)

def key (j : Fin n) : List (Fin q) := (positions r).map (σ ∘ word A j)

theorem key_length (j : Fin n) : (key σ A j).length = 2 * r := by
  simp [key, length_positions]

theorem key_eq_iff (i j : Fin n) : key σ A i = key σ A j ↔ word A i = word A j := by
  unfold key
  constructor
  · intro h
    exact funext fun p => σ.injective (List.map_inj_left.mp h p (mem_positions p))
  · intro h
    rw [h]

def output : State q (Fin n) := scan (key σ A) (List.finRange n)

def count : ℕ := (output σ A).kept.length

theorem output_valid : Valid (key σ A) (List.finRange n) (output σ A) :=
  scan_valid _ _

/-- Scan once, and retain one original label per distinct ordered pair. -/
def compression : Compression A (count σ A) where
  rep := repMap (output σ A).kept
  cover := by
    intro i
    obtain ⟨j, hj, he⟩ := (output_valid σ A).covers i (List.mem_finRange i)
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hj
    exact ⟨k, by rw [repMap_eq]; exact (key_eq_iff σ A _ _).mp he⟩
  unique := by
    rw [repMap_eq]
    intro i j hij
    have he := (key_eq_iff σ A _ _).mpr hij
    have hi := (output_valid σ A).reflects _ ((output σ A).kept.get_mem i)
    have hj := (output_valid σ A).reflects _ ((output σ A).kept.get_mem j)
    rw [he, hj] at hi
    exact (List.nodup_iff_injective_get.mp (output_valid σ A).nodup) (Option.some.inj hi.symm)

theorem reduced_distinct :
    Function.Injective (word (compression σ A).reduced) :=
  (compression σ A).unique

/-- Add the input label list, survivor table, optional dense matrix copy
and a single map over the solver's selected labels. -/
def work (s : Selection (count σ A)) : ℕ :=
  (output σ A).work + n + count σ A + (2 * count σ A) * r + s.card

theorem work_bound (hr : 0 < r) (s : Selection (count σ A)) :
    work σ A s ≤ (q + 8) * (2 * n) * r := by
  have hc : count σ A ≤ n := (compression σ A).count_le
  have hs : s.card ≤ n := (show s.card ≤ count σ A by
    simpa using Finset.card_le_univ s).trans hc
  have hw : (output σ A).work ≤ n * ((q + 3) * (2 * r) + 4) := by
    simpa [output] using scan_count _ (key_length σ A) (List.finRange n)
  have hn : n ≤ n * r := Nat.le_mul_of_pos_right _ hr
  unfold work
  calc
    _ ≤ n * ((q + 3) * (2 * r) + 4) + n + n + (2 * n) * r + n :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hw n) hc)
        (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hc))) hs
    _ ≤ _ := by nlinarith

/-- Wrap any solver on matrices with pairwise distinct ordered pairs. -/
def run (solve : ∀ m, PairMatrix F r m → Selection m) : Selection n :=
  let c := compression σ A
  c.lift (solve _ c.reduced)

theorem run_optimal [Field F] (hA : Admissible A)
    (solve : ∀ m, PairMatrix F r m → Selection m)
    (hsolve : ∀ m (B : PairMatrix F r m), Admissible B →
      Function.Injective (word B) → Optimal B (solve m B)) :
    Optimal A (run σ A solve) :=
  (compression σ A).lift_optimal (hsolve _ _ ((compression σ A).admissible hA)
    (reduced_distinct σ A))

end UMP.Dedup
