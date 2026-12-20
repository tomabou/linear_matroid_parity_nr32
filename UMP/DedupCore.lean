import UMP.Problem
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Compression of repeated ordered pairs

A compression consists of retained original labels and proofs of coverage
and uniqueness. Only lifting uses the stored labels. The inverse map on
all original labels is proof-only.
-/

namespace UMP.Dedup

variable {F : Type} {r n m : ℕ}

/-- The bit distinguishes the two columns. Reversing them does not in general
give the same word. -/
def word (A : PairMatrix F r n) (j : Fin n) : Fin r × Bool → F :=
  fun p => A p.1 (j, p.2)

def relabel (A : PairMatrix F r n) (g : Fin m → Fin n) : PairMatrix F r m :=
  A.submatrix id (Prod.map g id)

structure Compression (A : PairMatrix F r n) (m : ℕ) where
  rep : Fin m → Fin n
  cover : ∀ i, ∃ j, word A (rep j) = word A i
  unique : Function.Injective (word A ∘ rep)

/-- An independent selection cannot contain repeated ordered pairs. -/
theorem distinct [Field F] {A : PairMatrix F r n} {s : Selection n}
    (h : Independent A s) : Set.InjOn (word A) ↑s := by
  intro i hi j hj he
  have ec : columns A s (⟨i, hi⟩, false) = columns A s (⟨j, hj⟩, false) :=
    funext fun a => congrFun he (a, false)
  exact congrArg (fun p : ↥s × Bool => p.1.val) (LinearIndependent.injective h ec)

/-- A map of labels need not be injective outside the selection. -/
theorem independent_image [Field F] {A : PairMatrix F r n} {g : Fin m → Fin n}
    {s : Selection m} (h : Independent (relabel A g) s) :
    Independent A (s.image g) ∧ (s.image g).card = s.card := by
  refine ⟨?_, Finset.card_image_of_injOn ?_⟩
  · let φ : ↥s × Bool → ↥(s.image g) × Bool :=
      fun p => (⟨g p.1.val, Finset.mem_image_of_mem g p.1.property⟩, p.2)
    have hf : Function.Surjective φ := by
      rintro ⟨⟨j,hj⟩,b⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact ⟨(⟨i, hi⟩, b), rfl⟩
    change LinearIndependent F (columns A (s.image g) ∘ φ) at h
    have hs := Function.rightInverse_surjInv hf
    have hh := h.comp (Function.surjInv hf) hs.injective
    have he : (columns A (s.image g) ∘ φ) ∘ Function.surjInv hf =
        columns A (s.image g) := funext fun j => congrArg _ (hs j)
    rwa [he] at hh
  · intro i hi j hj he
    apply distinct h hi hj
    change word A (g i) = word A (g j)
    rw [he]

namespace Compression

variable {A : PairMatrix F r n} (c : Compression A m)

def reduced : PairMatrix F r m := relabel A c.rep

theorem rep_injective : Function.Injective c.rep :=
  fun _ _ h => c.unique (congrArg (word A) h)

/-- Map through an embedding, so lifting never has to test for duplicates. -/
def lift (s : Selection m) : Selection n := s.map ⟨c.rep, c.rep_injective⟩

theorem lift_eq_image (s : Selection m) : c.lift s = s.image c.rep :=
  Finset.map_eq_image ⟨c.rep, c.rep_injective⟩ s

theorem lift_card (s : Selection m) : (c.lift s).card = s.card :=
  Finset.card_map _

noncomputable def pack (j : Fin n) : Fin m := (c.cover j).choose

theorem word_pack (j : Fin n) : word A (c.rep (c.pack j)) = word A j :=
  (c.cover j).choose_spec

theorem pack_rep : Function.LeftInverse c.pack c.rep :=
  fun j => c.unique (c.word_pack (c.rep j))

theorem restore : relabel c.reduced c.pack = A := by
  ext i ⟨j, b⟩
  exact congrFun (c.word_pack j) (i, b)

theorem col_range : Set.range c.reduced.col = Set.range A.col := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨j,b⟩,rfl⟩
    exact ⟨(c.rep j,b), rfl⟩
  · rintro _ ⟨⟨j,b⟩,rfl⟩
    exact ⟨(c.pack j,b), funext fun i => congrFun (c.word_pack j) (i,b)⟩

include c

theorem count_le : m ≤ n := by
  simpa using Fintype.card_le_of_injective c.rep c.pack_rep.injective

theorem alphabet_bound [Fintype F] : m ≤ Fintype.card F ^ (2 * r) := by
  simpa [Fintype.card_fun, Nat.mul_comm] using
    Fintype.card_le_of_injective (word A ∘ c.rep) c.unique

variable [Field F]

theorem rank : c.reduced.rank = A.rank := by
  refine le_antisymm (A.rank_submatrix_le id (Prod.map c.rep id)) ?_
  calc
    A.rank = (relabel c.reduced c.pack).rank :=
      congrArg (fun B : PairMatrix F r n => B.rank) c.restore.symm
    _ ≤ c.reduced.rank := c.reduced.rank_submatrix_le id (Prod.map c.pack id)

theorem admissible (h : Admissible A) : Admissible c.reduced :=
  ⟨h.1, c.rank.trans h.2⟩

theorem lift_independent {s : Selection m} (h : Independent c.reduced s) :
    Independent A (c.lift s) ∧ (c.lift s).card = s.card := by
  rw [c.lift_eq_image]
  exact independent_image h

theorem pack_independent {t : Selection n} (h : Independent A t) :
    Independent c.reduced (t.image c.pack) ∧ (t.image c.pack).card = t.card := by
  apply independent_image
  rwa [c.restore]

theorem lift_optimal {s : Selection m} (h : Optimal c.reduced s) :
    Optimal A (c.lift s) := by
  obtain ⟨hs, he⟩ := c.lift_independent h.1
  refine ⟨hs, fun t ht => ?_⟩
  obtain ⟨ht', he'⟩ := c.pack_independent ht
  rw [he, ← he']
  exact h.2 _ ht'

theorem pack_optimal {t : Selection n} (h : Optimal A t) :
    Optimal c.reduced (t.image c.pack) := by
  obtain ⟨ht, he⟩ := c.pack_independent h.1
  refine ⟨ht, fun s hs => ?_⟩
  obtain ⟨hs', he'⟩ := c.lift_independent hs
  rw [he, ← he']
  exact h.2 _ hs'

theorem size_bounds [Fintype F] (h : Admissible A) :
    r ≤ 2 * m ∧ 2 * m ≤ min (2 * n) (2 * Fintype.card F ^ (2 * r)) := by
  refine ⟨?_, le_min (Nat.mul_le_mul_left 2 c.count_le) (Nat.mul_le_mul_left 2 c.alphabet_bound)⟩
  have hw := c.reduced.rank_le_card_width
  rw [(c.admissible h).2] at hw
  simpa [Nat.mul_comm] using hw

theorem log_bound [Fintype F] :
    Real.log ((2 : ℝ) * m + 2) ≤
      (Real.log 4 + 2 * Real.log (Fintype.card F)) * ((r : ℝ) + 1) := by
  have hp : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hp
  have hq' : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hm : (m : ℝ) ≤ (Fintype.card F : ℝ) ^ (2 * r) := by exact_mod_cast c.alphabet_bound
  have hL : 0 ≤ Real.log (Fintype.card F) := Real.log_nonneg hq
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc
    _ ≤ Real.log (4 * (Fintype.card F : ℝ) ^ (2 * r)) :=
      Real.log_le_log (by positivity) (by linarith [one_le_pow₀ hq (n := 2 * r)])
    _ = Real.log 4 + (↑(2 * r : ℕ) : ℝ) * Real.log (Fintype.card F) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    _ ≤ _ := by
      push_cast
      linarith [mul_nonneg h4 (Nat.cast_nonneg (α := ℝ) r)]

end Compression

end UMP.Dedup
