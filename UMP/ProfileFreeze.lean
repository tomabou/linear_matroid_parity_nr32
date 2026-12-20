import UMP.Profile

/-!
# Projective freezing and profile sharing in §6.4

Earlier responses may live in a field extension of the finite coefficient
field. The final variables occur linearly. Testing this one homogeneous
linear layer on coordinate assignments is equivalent to comparing its
coefficients, even over a finite field. It does not evaluate the earlier
polynomials at field elements.
-/

namespace UMP.Profile

section Rays
variable {K S R F : Type*} [Field K]

/-- All order-two minors vanish; zero vectors are permitted. -/
def Parallel (u v : S → K) : Prop :=
  ∀ i j, u i * v j = u j * v i

theorem Parallel.symm {u v : S → K} (h : Parallel u v) : Parallel v u := by
  intro i j
  rw [mul_comm (v i), mul_comm (v j), h j i]

/-- A dead middle ray cannot establish a tie. -/
theorem Parallel.trans_live {u v w : S → K} (h : Parallel u v) (g : Parallel v w)
    (hv : v ≠ 0) : Parallel u w := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hv
  change v k ≠ 0 at hk
  intro i j
  apply mul_right_cancel₀ hk
  calc
    u i * w j * v k = (u i * v k) * w j := by ac_rfl
    _ = u k * (v i * w j) := by rw [h i k, mul_assoc]
    _ = u k * (v j * w i) := by rw [g i j]
    _ = (u j * v k) * w i := by rw [← mul_assoc, ← h j k]
    _ = u j * w i * v k := by ac_rfl

/-- All contributing rows of this target have one projective direction. -/
def Frozen [Zero F] (row : R → S → K) (w : R → F) : Prop :=
  ∀ i j, w i ≠ 0 → w j ≠ 0 → Parallel (row i) (row j)

variable [Fintype R]

def combination (row : R → S → K) (a : R → K) (s : S) : K :=
  ∑ i, a i * row i s

theorem parallel_combination (row : R → S → K) (a : R → K) (v : S → K)
    (support : ∀ i, a i ≠ 0 → Parallel (row i) v) :
    Parallel (combination row a) v := by
  intro i j
  simp only [combination, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : a r = 0
  · simp [h]
  · rw [mul_assoc, support r h i j, ← mul_assoc]

/-- Any old ray supplied by a continuing probe may be a combination of
several contributors, as happens for a retained reverse connector. -/
def Supplied [Zero F] (row : R → S → K) (w : R → F) (v : S → K) : Prop :=
  ∃ a : R → K, (∀ i, w i = 0 → a i = 0) ∧ combination row a = v

theorem supplied_multiple [Zero F] (row : R → S → K) (w : R → F)
    (r : R) (hr : w r ≠ 0) (k₀ : K) :
    Supplied row w (fun i => k₀ * row r i) := by
  classical
  refine ⟨fun i => if i = r then k₀ else 0, ?_, ?_⟩
  · intro i hi
    have hir : i ≠ r := fun e => hr (e ▸ hi)
    simp [hir]
  · funext i
    simp [combination, ite_mul]

variable [Field F] (φ : F →+* K)

omit [Fintype R] in
private theorem embedded : Function.Injective φ := by
  intro a b hab
  by_contra hne
  have h := congrArg φ (mul_inv_cancel₀ (sub_ne_zero.mpr hne))
  rw [map_mul, map_sub, hab, sub_self, zero_mul, map_one] at h
  exact zero_ne_one h

/-- Section 6.1, one layer of equation (6.2) with fresh final variables. -/
def response (row : R → S → K) (w : R → F) (x : R → K) : S → K :=
  combination row (fun i => x i * φ (w i))

theorem response_unit [DecidableEq R] (row : R → S → K) (w : R → F)
    (r : R) (i : S) :
    response φ row w (fun a => if a = r then 1 else 0) i =
      φ (w r) * row r i := by
  simp [response, combination, ite_mul]

/-- Precise profile sharing. Entries of dead rows are irrelevant. -/
theorem response_eq_iff (row : R → S → K) (w w' : R → F) :
    (∀ x, response φ row w x = response φ row w' x) ↔
      ∀ r, row r ≠ 0 → w r = w' r := by
  classical
  constructor
  · intro eq r hr
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
    change row r i ≠ 0 at hi
    have h := congrFun (eq (fun a => if a = r then 1 else 0)) i
    rw [response_unit, response_unit] at h
    exact (embedded φ) (mul_right_cancel₀ hi h)
  · intro he x
    funext i
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : row r = 0
    · simp [hr]
    · simp only [he r hr]

theorem response_zero_iff (row : R → S → K) (w : R → F) :
    (∀ x, response φ row w x = 0) ↔ ∀ i, row i ≠ 0 → w i = 0 := by
  have h0 (x : R → K) : response φ row 0 x = 0 := by
    funext i
    simp [response, combination]
  simpa only [h0, Pi.zero_apply] using response_eq_iff φ row w 0

/-- If the old flag is frozen, every supplied earlier ray is tied to its
target for all assignments of the final variables. -/
theorem Frozen.parallel_supplied {row : R → S → K} {w : R → F} {v : S → K}
    (fr : Frozen row w) (hv : Supplied row w v) (x : R → K) :
    Parallel (response φ row w x) v := by
  obtain ⟨a,ha,rfl⟩ := hv
  apply parallel_combination
  intro i hi
  have hwi : w i ≠ 0 := by
    intro h
    simp [h] at hi
  apply Parallel.symm
  apply parallel_combination
  intro j hj
  exact fr j i (fun h => hj (ha j h)) hwi

/-- A transported nonzero earlier ray is independent of the fresh final
variables. Its tie to the new target forces all live contributors to agree. -/
theorem frozen_of_tie (row : R → S → K) (w : R → F) (v : S → K)
    (hv : v ≠ 0) (tie : ∀ x, Parallel (response φ row w x) v) :
    Frozen row w := by
  classical
  have each (r : R) (hw : w r ≠ 0) : Parallel (row r) v := by
    intro i j
    have h := tie (fun a => if a = r then 1 else 0) i j
    rw [response_unit, response_unit, mul_assoc, mul_assoc] at h
    have hn : φ (w r) ≠ 0 := by
      rw [← map_zero φ]
      exact (embedded φ).ne hw
    exact mul_left_cancel₀ hn h
  intro i j hi hj
  exact (each i hi).trans_live (each j hj).symm hv

end Rays

section Transitions

variable {F K K' S S' R R' P : Type*} [Field F] [Field K] [Field K']
variable [Fintype R] [Fintype R']
variable (φ : F →+* K) (ψ : F →+* K')

/-- The fixed-probe persistence premise is separated from the numerical test.
Old and new earlier responses may be indexed by different source sets. -/
def PreservesTies (before : R → S → K) (after : R' → S' → K')
    (w : R → F) (w' : R' → F) (lo : P → S → K) (lo' : P → S' → K') : Prop :=
  ∀ p, (∀ x, Parallel (response φ before w x) (lo p)) →
    ∀ x, Parallel (response ψ after w' x) (lo' p)

theorem freeze_transfer {before : R → S → K} {after : R' → S' → K'}
    {w : R → F} {w' : R' → F} {lo : P → S → K} {lo' : P → S' → K'}
    (fr : Frozen before w)
    (pres : PreservesTies φ ψ before after w w' lo lo')
    (witness : ∃ p, Supplied before w (lo p) ∧ lo' p ≠ 0) :
    Frozen after w' := by
  obtain ⟨p,hp,live⟩ := witness
  apply frozen_of_tie ψ after w' (lo' p) live
  exact pres p (fr.parallel_supplied φ hp)

/-- If equality of responses persists, a shared flag never needs to split. -/
theorem sharing_persists (before : R → S → K) (after : R' → S' → K')
    (u v : R → F) (u' v' : R' → F)
    (old : ∀ i, before i ≠ 0 → u i = v i)
    (pres : (∀ x, response φ before u x = response φ before v x) →
        ∀ y, response ψ after u' y = response ψ after v' y) :
    ∀ i, after i ≠ 0 → u' i = v' i :=
  (response_eq_iff ψ after u' v').mp (pres ((response_eq_iff φ before u v).mpr old))

end Transitions

namespace Change
open Matrix

variable {F A I U Y E V : Type*} [Field F]
variable [Fintype I] [Fintype U] [Fintype Y] [Fintype E] [Fintype V]
variable [DecidableEq Y] [DecidableEq V]

/-- One representative per distinct new unfrozen class. The earlier responses
may be over different field extensions. The active-row map can repeat the same
physical row for distinct choices at a reverse connector. -/
theorem count_thawed (c : Change F A I U Y E V) [Fintype F]
    (L : Matrix (Y ⊕ V) (I ⊕ U) F) (inv : L * c.nextCore = 1)
    {R T R₀ P S₀ S K₀ K : Type*} [Fintype T] [Fintype R₀] [Fintype R]
    [Field K₀] [Field K] (φ : F →+* K₀) (ψ : F →+* K)
    (active : R → A ⊕ (Y ⊕ V))
    (z : T → A → F) (h : T → Y ⊕ E → F) (hp : T → Y ⊕ V → F)
    (old : ∀ t i, c.g (z t) (h t) (c.kept i) = 0)
    (new : ∀ t, c.nextCore *ᵥ hp t = z t ∘ c.rows)
    (before : R₀ → S₀ → K₀) (now : R → S → K)
    (lo : P → S₀ → K₀) (lo' : P → S → K)
    (prior : T → R₀ → F)
    (frozen : ∀ t, Frozen before (prior t))
    (pres : ∀ t, PreservesTies φ ψ before now (prior t)
        (c.after (z t) (hp t) ∘ active) lo lo')
    (direct_hit : ∀ t r, c.direct (z t) (h t) (active r) ≠ 0 →
        ∃ p, Supplied before (prior t) (lo p) ∧ lo' p ≠ 0)
    (thawed : ∀ t, ¬ Frozen now (c.after (z t) (hp t) ∘ active))
    (distinct : Function.Injective fun t => c.after (z t) (hp t) ∘ active) :
    Fintype.card T ≤ Fintype.card F ^ (Fintype.card U + Fintype.card E) := by
  apply c.count_distinct L inv active z h hp old new _ distinct
  intro t r
  by_contra hne
  exact thawed t (freeze_transfer φ ψ (frozen t) (pres t) (direct_hit t r hne))

end Change
end UMP.Profile
