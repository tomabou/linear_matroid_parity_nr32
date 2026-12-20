import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Virtual rows and fixed probes (§8.2)

I indexes virtual rows; J indexes physical donor rows. The stamp of a row
orders its current lifetime. Moving one row to the end changes its stamp,
so that no physical permutation of a dense table is necessary. The probe
is fixed throughout a transition.
-/

namespace UMP.Virtual

open Matrix Finset

variable {K I J C : Type*} [Field K]

/-- The cursor is the first stamp still eligible for inspection. -/
def ZeroBefore (stamp : I → ℕ) (h : ℕ) (y : I → K) : Prop :=
  ∀ i, stamp i < h → y i = 0

def First (stamp : I → ℕ) (q : I → K) (p : I) : Prop :=
  q p ≠ 0 ∧ ZeroBefore stamp (stamp p) q

theorem first_exists [Fintype I] (stamp : I → ℕ) (q : I → K) (hq : q ≠ 0) :
    ∃ p, First stamp q p := by
  classical
  let s := univ.filter fun i => q i ≠ 0
  have hn : s.Nonempty := by
    by_contra h
    apply hq
    funext i
    by_contra hi
    exact h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨p, hp, hm⟩ := exists_min_image s stamp hn
  refine ⟨p, (mem_filter.mp hp).2, ?_⟩
  intro i hi
  by_contra h
  exact Nat.not_le.mpr hi (hm i (mem_filter.mpr ⟨mem_univ _, h⟩))

/-- A scan of the suffix suffices for a correct negative decision. -/
theorem exhausted_iff {stamp : I → ℕ} {h : ℕ} {y : I → K}
    (hz : ZeroBefore stamp h y) :
    (∀ i, h ≤ stamp i → y i = 0) ↔ y = 0 := by
  constructor
  · intro hs
    funext i
    exact (lt_or_ge (stamp i) h).elim (hz i) (hs i)
  · rintro rfl i _
    rfl

theorem sweep_forward {stamp : I → ℕ} {h k : ℕ} {y : I → K}
    (hz : ZeroBefore stamp h y)
    (hs : ∀ i, h ≤ stamp i → stamp i < k → y i = 0) :
    ZeroBefore stamp k y := by
  intro i hi
  rcases lt_or_ge (stamp i) h with h' | h'
  · exact hz i h'
  · exact hs i h' hi

/-- A fresh stamp preserves distinctness even when a slot is reused. -/
theorem fresh_injective [DecidableEq I] {stamp : I → ℕ} (p : I) (n : ℕ)
    (hin : Function.Injective stamp) (hnew : ∀ i, stamp i < n) :
    Function.Injective (Function.update stamp p n) := by
  intro i j he
  by_cases hi : i = p
  · subst i
    rw [Function.update_self] at he
    by_cases hj : j = p
    · exact hj.symm
    · rw [Function.update_of_ne hj] at he
      exact ((hnew j).ne he.symm).elim
  · rw [Function.update_of_ne hi] at he
    by_cases hj : j = p
    · subst j
      rw [Function.update_self] at he
      exact ((hnew i).ne he).elim
    · rw [Function.update_of_ne hj] at he
      exact hin he

section Physical
variable [Fintype J] [Fintype C] {G : Matrix I J K}

theorem physical_zero_iff (hg : Function.Injective G.mulVec)
    (M : Matrix J C K) (α : C → K) :
    (G * M) *ᵥ α = 0 ↔ M *ᵥ α = 0 := by
  rw [← mulVec_mulVec]
  constructor
  · intro h
    exact hg (h.trans (mulVec_zero G).symm)
  · intro h
    rw [h, mulVec_zero]

theorem probe_correct (hg : Function.Injective G.mulVec)
    (M : Matrix J C K) (α : C → K) {stamp : I → ℕ} {h : ℕ}
    (before : ZeroBefore stamp h ((G * M) *ᵥ α)) :
    (∀ i, h ≤ stamp i → ((G * M) *ᵥ α) i = 0) ↔ M *ᵥ α = 0 :=
  (exhausted_iff before).trans (physical_zero_iff hg M α)

theorem physical_witness (G : Matrix I J K) (M : Matrix J C K)
    {α : C → K} {i : I} (hi : ((G * M) *ᵥ α) i ≠ 0) :
    ∃ j, (M *ᵥ α) j ≠ 0 := by
  by_contra h
  have he : M *ᵥ α = 0 := by
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  apply hi
  rw [← mulVec_mulVec, he, mulVec_zero]
  rfl

omit [Fintype C] in
/-- If the transformed factor vanishes, no update is needed. -/
theorem zero_factor (hg : Function.Injective G.mulVec) {u : J → K}
    (h : G *ᵥ u = 0) (v : C → K) (M : Matrix J C K) :
    M + vecMulVec u v = M := by
  have hu := hg (h.trans (mulVec_zero G).symm)
  rw [hu, zero_vecMulVec, add_zero]

end Physical

section Pivot

variable [DecidableEq I]

/-- Coefficients of the single eliminated column. The pivot itself is unchanged. -/
def coeff (q : I → K) (p : I) (i : I) : K :=
  if i = p then 0 else q i / q p

def elim (q : I → K) (p : I) : Matrix I I K :=
  1 - vecMulVec (coeff q p) (Pi.single p 1)

def undo (q : I → K) (p : I) : Matrix I I K :=
  1 + vecMulVec (coeff q p) (Pi.single p 1)

/-- One outer product on a table A. -/
def sweep (q : I → K) (p : I) (A : Matrix I C K) : Matrix I C K :=
  A - vecMulVec (coeff q p) (A.row p)

/-- The second outer product is added only to the measured table. -/
def correct (q : I → K) (p : I) (V : Matrix I C K) (v : C → K) : Matrix I C K :=
  sweep q p V + vecMulVec (Pi.single p (q p)) v

variable [Fintype I]

theorem sweep_eq (q : I → K) (p : I) (A : Matrix I C K) :
    sweep q p A = elim q p * A := by
  rw [elim, Matrix.sub_mul, Matrix.one_mul, vecMulVec_mul, single_one_vecMul, sweep]

theorem inverses (q : I → K) (p : I) :
    undo q p * elim q p = 1 ∧ elim q p * undo q p = 1 := by
  let N := vecMulVec (coeff q p) (Pi.single p 1)
  have hN : N * N = 0 := by
    unfold N
    rw [vecMulVec_mul_vecMulVec, single_dotProduct]
    simp [coeff]
  change (1 + N) * (1 - N) = 1 ∧ (1 - N) * (1 + N) = 1
  constructor
  · rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, hN, add_zero,
      add_sub_cancel_right]
  · rw [Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hN, sub_zero,
      sub_add_cancel]

theorem elim_bijective (q : I → K) (p : I) :
    Function.Bijective (elim q p).mulVec := by
  have hl : Function.LeftInverse (undo q p).mulVec (elim q p).mulVec := by
    intro x
    rw [mulVec_mulVec, (inverses q p).1, one_mulVec]
  have hr : Function.RightInverse (undo q p).mulVec (elim q p).mulVec := by
    intro x
    rw [mulVec_mulVec, (inverses q p).2, one_mulVec]
  exact ⟨hl.injective, hr.surjective⟩

theorem elim_apply (q : I → K) (p : I) (x : I → K) (i : I) :
    (elim q p *ᵥ x) i = x i - coeff q p i * x p := by
  rw [elim, sub_mulVec, one_mulVec, vecMulVec_mulVec, single_dotProduct, one_mul]
  rfl

theorem elim_pivot {q : I → K} {p : I} (hp : q p ≠ 0) :
    elim q p *ᵥ q = Pi.single p (q p) := by
  funext i
  rw [elim_apply]
  by_cases hi : i = p
  · subst i
    simp [coeff]
  · simp [coeff, hi, div_mul_cancel₀ _ hp]

/-- The entire physical-to-virtual transformation stays invertible. -/
theorem sweep_bijective [Fintype J] (q : I → K) (p : I) {G : Matrix I J K}
    (hG : Function.Bijective G.mulVec) :
    Function.Bijective (sweep q p G).mulVec := by
  have he : (sweep q p G).mulVec = (elim q p).mulVec ∘ G.mulVec := by
    funext x
    rw [Function.comp_apply, mulVec_mulVec, sweep_eq]
  rw [he]
  exact (elim_bijective q p).comp hG

/-- The new measured table is exactly the new basis times the updated data. -/
theorem correct_eq [Fintype J] (G : Matrix I J K) (M : Matrix J C K)
    (u : J → K) (v : C → K) (p : I) (hp : (G *ᵥ u) p ≠ 0) :
    correct (G *ᵥ u) p (G * M) v =
      sweep (G *ᵥ u) p G * (M + vecMulVec u v) := by
  rw [correct, sweep_eq, sweep_eq, Matrix.mul_add, Matrix.mul_assoc, mul_vecMulVec,
    ← mulVec_mulVec, elim_pivot hp]

/-- Update a precomputed column by the same eliminations as the basis.
This applies to every pending left factor of the simultaneous border. -/
theorem pending_factor [Fintype J] (q : I → K) (p : I)
    (G : Matrix I J K) (u : J → K) :
    sweep q p G *ᵥ u = elim q p *ᵥ (G *ᵥ u) := by
  rw [sweep_eq, mulVec_mulVec]

omit [Fintype I] in
theorem earlier_zero {stamp : I → ℕ} {q y : I → K} {p : I} {h : ℕ}
    (hp : First stamp q p) (hy : ZeroBefore stamp h y) {i : I} (hi : stamp i < h) :
    y i - coeff q p i * y p = 0 := by
  rw [hy i hi]
  by_cases he : stamp p < h
  · rw [hy p he, mul_zero, sub_zero]
  · have qi : q i = 0 := hp.2 i (by omega)
    simp [coeff, qi]

/-- No earlier uninspected nonzero is introduced during elimination. -/
theorem sweep_prefix [Fintype C] {stamp : I → ℕ} {q : I → K} {p : I} {h : ℕ}
    (hp : First stamp q p) {V : Matrix I C K} {α : C → K}
    (hy : ZeroBefore stamp h (V *ᵥ α)) :
    ZeroBefore stamp h (sweep q p V *ᵥ α) := by
  intro i hi
  rw [sweep_eq, ← mulVec_mulVec, elim_apply]
  exact earlier_zero hp hy hi

/-- The only changed row that may escape the prefix is moved to a new stamp.
The new stamp is at least the old "end" cursor, covering an exhausted query. -/
theorem correct_prefix [Fintype C] {stamp : I → ℕ} {q : I → K} {p : I} {h n : ℕ}
    (hp : First stamp q p) {V : Matrix I C K} {α : C → K} (v : C → K)
    (hy : ZeroBefore stamp h (V *ᵥ α)) (hn : h ≤ n) :
    ZeroBefore (Function.update stamp p n) h (correct q p V v *ᵥ α) := by
  intro i hi
  by_cases he : i = p
  · subst i
    rw [Function.update_self] at hi
    omega
  · rw [Function.update_of_ne he] at hi
    rw [correct, add_mulVec, Pi.add_apply, sweep_prefix hp hy i hi, zero_add,
      vecMulVec_mulVec]
    change (Pi.single p (q p) : I → K) i * _ = 0
    rw [Pi.single_eq_of_ne he, zero_mul]

/-- The same fixed functional can be used after a complete rank-one update. -/
theorem update_spec [Fintype J] [Fintype C]
    {stamp : I → ℕ} {h n : ℕ} {G : Matrix I J K} {M : Matrix J C K}
    {u : J → K} {p : I} {α : C → K} (v : C → K)
    (hG : Function.Bijective G.mulVec) (hp : First stamp (G *ᵥ u) p)
    (hy : ZeroBefore stamp h ((G * M) *ᵥ α)) (hn : h ≤ n) :
    let G' := sweep (G *ᵥ u) p G
    let V' := correct (G *ᵥ u) p (G * M) v
    Function.Bijective G'.mulVec ∧ V' = G' * (M + vecMulVec u v) ∧
      ZeroBefore (Function.update stamp p n) h (V' *ᵥ α) :=
  ⟨sweep_bijective _ _ hG, correct_eq G M u v p hp.1, correct_prefix hp v hy hn⟩

end Pivot

section Border

variable {A D : Type*} [Fintype J] [Fintype A]

/-- The bounded-column rule of §§6.3–6.4. Using the same physical selection
S on the direct snapshot, read these columns from the virtual table before
any correction. In particular no dense multiplication by G is needed. -/
theorem border_factor (G : Matrix I J K) (S : Matrix J A K) (B : Matrix A C K)
    (cols : Finset D) (key : D → C) (c : D → K) :
    G *ᵥ (S *ᵥ (∑ i ∈ cols, c i • B.col (key i))) =
      ∑ i ∈ cols, c i • (G * (S * B)).col (key i) := by
  rw [mulVec_sum, mulVec_sum]
  apply sum_congr rfl
  intro i _
  rw [mulVec_smul, mulVec_smul]
  rfl

omit [Fintype J] in
/-- The selected physical matrix receives exactly one rank-one term. -/
theorem select_outer (S : Matrix J A K) (B : Matrix A C K)
    (u : A → K) (v : C → K) :
    S * (B + vecMulVec u v) = S * B + vecMulVec (S *ᵥ u) v := by
  rw [Matrix.mul_add, mul_vecMulVec]

end Border

end UMP.Virtual
