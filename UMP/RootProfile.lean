import UMP.RootScan
import UMP.RootLift

/-!
# Same-level tests under an additive rank-two Schur pivot

Each active option has its own indeterminate. A row stands for an option,
so the numerical coefficients of two different rows are allowed to agree.
The relation transported by a pivot concerns true directions. Class IDs
may be a strict refinement on the live rows.
-/

namespace UMP.Root.UnitStep
open UMP.Profile

variable {K R S J G : Type*} [Field K]

theorem liveLeft {v w : S → K} (h : Independent v w) : v ≠ 0 := by
  rintro rfl
  obtain ⟨i,j,ne⟩ := h
  exact ne (by simp)

theorem swap {v w : S → K} (h : Independent v w) : Independent w v :=
  (independent_iff _ _).mpr (fun e => (independent_iff _ _).mp h e.symm)

/-- Rank at most one on the live numerical rows. -/
def RankOne (r : R → S → K) (c d : R → K) : Prop :=
  ∀ i j, r i ≠ 0 → r j ≠ 0 → ¬ Cross c d i j

/-- All nonzero contributions to either column have one true direction.
Zero rows are harmless because they are parallel to every vector. -/
def Mono (r : R → S → K) (c d : R → K) : Prop :=
  ∀ i j, Incident c d i → Incident c d j → Parallel (r i) (r j)

/-- Once a live minor is nonzero, a tie forces all contributing rays to
be parallel. This includes rows with equal numerical coefficients. -/
theorem classify [Fintype R] (r : R → S → K) (c d : R → K) :
    ¬Independent (ray r c) (ray r d) ↔ RankOne r c d ∨ Mono r c d := by
  rw [equal_age]
  constructor
  · intro hn
    by_cases h : RankOne r c d
    · exact .inl h
    right
    have tied (i j : R) (hij : Cross c d i j) : Parallel (r i) (r j) :=
      of_not_not fun ne => hn ⟨i,j,hij,(independent_iff _ _).mpr ne⟩
    unfold RankOne at h
    push Not at h
    obtain ⟨e,f,he,hf,cross⟩ := h
    have side (i : R) (hi : Incident c d i) : Parallel (r e) (r i) := by
      by_cases hei : Cross c d e i
      · exact tied e i hei
      have hif : Cross c d i f := of_not_not fun no => tied_rows hi hei no cross
      exact (tied e f cross).trans_live (tied i f hif).symm hf
    intro i j hi hj
    exact (side i hi).symm.trans_live (side j hj) he
  · rintro (one|mono) ⟨i,j,hij,h⟩
    · exact one i j (liveLeft h) (liveLeft (swap h)) hij
    · exact (independent_iff _ _).mp h
        (mono i j (Cross.left hij) (Cross.left (Cross.flip hij)))

/-- Actual row combinations in a two-column Schur update. -/
structure Pivot (R K : Type*) [Field K] where
  e : R
  f : R
  v : R → K
  w : R → K
  ok : Cross v w e f

namespace Pivot
variable (p : Pivot R K)

def det : K := p.v p.e * p.w p.f - p.v p.f * p.w p.e

theorem nz : p.det ≠ 0 := sub_ne_zero.mpr p.ok

def left (i : R) : K := (p.v i * p.w p.f - p.v p.f * p.w i) / p.det

def right (i : R) : K := (p.v p.e * p.w i - p.v i * p.w p.e) / p.det

def update (c : R → K) (i : R) : K :=
  c i - p.left i * c p.e - p.right i * c p.f

theorem killV (i : R) : p.update p.v i = 0 := by
  unfold update left right
  have h := p.nz
  field_simp
  unfold det
  ring

theorem killW (i : R) : p.update p.w i = 0 := by
  unfold update left right
  have h := p.nz
  field_simp
  unfold det
  ring

/-- One multiplication of the three input rows by an arbitrary column. -/
theorem mix {c d : R → K} {i j : R}
    (hi : c i * d j = c j * d i)
    (he : c p.e * d j = c j * d p.e)
    (hf : c p.f * d j = c j * d p.f) :
    p.update c i * d j = c j * p.update d i := by
  simp only [update, sub_mul, mul_sub, mul_assoc, hi, he, hf]
  ring

/-- All three-by-three cross terms vanish before recombination. -/
theorem mixBoth {c d : R → K} {i j : R}
    (h : ∀ a b, (a = i ∨ a = p.e ∨ a = p.f) → (b = j ∨ b = p.e ∨ b = p.f) →
      c a * d b = c b * d a) :
    p.update c i * p.update d j = p.update c j * p.update d i := by
  have each (b : R) (hb : b = j ∨ b = p.e ∨ b = p.f) :
      p.update c i * d b = c b * p.update d i :=
    p.mix (h _ _ (.inl rfl) hb) (h _ _ (.inr (.inl rfl)) hb) (h _ _ (.inr (.inr rfl)) hb)
  have hj := each j (.inl rfl)
  have he := each p.e (.inr (.inl rfl))
  have hf := each p.f (.inr (.inr rfl))
  change _ * (d j - p.left j * d p.e - p.right j * d p.f) =
    (c j - p.left j * c p.e - p.right j * c p.f) * _
  rw [mul_sub, mul_sub, mul_left_comm _ (p.left j), mul_left_comm _ (p.right j), hj, he, hf]
  ring
end Pivot


/-- A successful step transports three invariants at once. The last two
fields say every surviving direction used to be independent of each of the
consumed inputs separately. There is no assertion of joint independence. -/
structure Progress (r n : R → S → K) (e f : R) : Prop where
  picked : Independent (r e) (r f)
  live : ∀ i, n i ≠ 0 → r i ≠ 0
  ties : ∀ i j, Independent (n i) (n j) → Independent (r i) (r j)
  left : ∀ i, n i ≠ 0 → Independent (r i) (r e)
  right : ∀ i, n i ≠ 0 → Independent (r i) (r f)

/-- Pass a column to the next field without choosing any evaluations. -/
noncomputable def pass [Fintype R] (r : R → S → K) (c : R → K) (s : S) :
    RationalWeights R K := asGeneric R K (ray r c s)

theorem pass_zero [Fintype R] (r : R → S → K) (c : R → K) :
    pass r c = 0 ↔ ∀ i, r i ≠ 0 → c i = 0 := by
  rw [← ray_eq_zero]
  constructor
  · intro h
    funext i
    apply generic_injective R K
    rw [Pi.zero_apply,map_zero]
    exact congrFun h i
  · intro h
    funext i
    simp [pass,h]

theorem pass_pair [Fintype R] (r : R → S → K) (c d : R → K) :
    Independent (pass r c) (pass r d) ↔
    ∃ i j, Cross c d i j ∧ Independent (r i) (r j) := by
  have eq : Independent (pass r c) (pass r d) ↔ Independent (ray r c) (ray r d) := by
    simp only [Independent, pass, ← map_mul, ne_eq, (generic_injective R K).eq_iff]
  exact eq.trans (equal_age r c d)

namespace Progress
variable {r n : R → S → K} {e f : R} (h : Progress r n e f)

include h

theorem keepColors (color : R → G)
    (sound : ∀ i j, r i ≠ 0 → r j ≠ 0 → color i = color j → Parallel (r i) (r j)) :
    ∀ i j, n i ≠ 0 → n j ≠ 0 → color i = color j → Parallel (n i) (n j) := by
  intro i j hi hj same
  by_contra ne
  have old := h.ties i j ((independent_iff _ _).mpr ne)
  exact (independent_iff _ _).mp old (sound _ _ (h.live _ hi) (h.live _ hj) same)

omit h
variable {p : Pivot R K} (step : Progress r n p.e p.f)
include step
variable [Fintype R]

theorem dead {c : R → K} (hd : pass r c = 0) :
    pass n (p.update c) = 0 := by
  rw [pass_zero] at hd ⊢
  intro i hi
  simp [Pivot.update,hd i (step.live i hi), hd p.e (liveLeft step.picked),
    hd p.f (liveLeft (swap step.picked))]

/-- Any old tie kills all six numerical minors on two newly independent
rows and the two old pivot rows. This avoids computing projective names. -/
theorem preserve (c d : R → K)
    (yes : Independent (pass n (p.update c)) (pass n (p.update d))) :
    Independent (pass r c) (pass r d) := by
  rw [pass_pair] at yes ⊢
  obtain ⟨i,j,cross,ind⟩ := yes
  have li := liveLeft ind
  have lj := liveLeft (swap ind)
  by_contra hn
  have tied (a b : R) (h₀ : Independent (r a) (r b)) :
      c a * d b = c b * d a := of_not_not fun hm => hn ⟨a,b,hm,h₀⟩
  apply cross
  apply p.mixBoth
  rintro _ _ (rfl|rfl|rfl) (rfl|rfl|rfl)
  · exact tied _ _ (step.ties _ _ ind)
  · exact tied _ _ (step.left _ li)
  · exact tied _ _ (step.right _ li)
  · exact tied _ _ (swap (step.left _ lj))
  · rfl
  · exact tied _ _ step.picked
  · exact tied _ _ (swap (step.right _ lj))
  · exact tied _ _ (swap step.picked)
  · rfl

/-- Every newly live target was independent of either old pivot column.
One nonzero coordinate of that pivot suffices for cancellation. -/
theorem consumed {c d : R → K} (hd : d p.e ≠ 0 ∨ d p.f ≠ 0)
    (killed : ∀ i, p.update d i = 0) (hc : pass n (p.update c) ≠ 0) :
    Independent (pass r c) (pass r d) := by
  rw [pass_pair]
  by_contra hn
  apply hc
  rw [pass_zero]
  intro i hi
  have tied (a b : R) (h₀ : Independent (r a) (r b)) :
      c a * d b = c b * d a := of_not_not fun hm => hn ⟨a,b,hm,h₀⟩
  rcases hd with he | hf
  · apply mul_right_cancel₀ he
    rw [p.mix (tied _ _ (step.left i hi)) rfl (tied _ _ (swap step.picked)),killed,mul_zero,zero_mul]
  · apply mul_right_cancel₀ hf
    rw [p.mix (tied _ _ (step.right i hi)) (tied _ _ step.picked) rfl,killed,mul_zero,zero_mul]

/-- Input to the next level can duplicate columns. Only the pivot pair
itself is required to have a nonzero numerical minor. -/
theorem advance (A : J → R → K) {v w : J} (hv : A v = p.v) (hw : A w = p.w) :
    Progress (fun j => pass r (A j)) (fun j => pass n (p.update (A j))) v w := by
  have nzv : p.v p.e ≠ 0 ∨ p.v p.f ≠ 0 := by
    by_contra! no
    exact p.ok (by rw [no.1,no.2,zero_mul,zero_mul])
  have nzw : p.w p.e ≠ 0 ∨ p.w p.f ≠ 0 := by
    by_contra! no
    exact p.ok (by rw [no.1,no.2,mul_zero,mul_zero])
  constructor
  · rw [hv, hw, pass_pair]
    exact ⟨p.e,p.f,p.ok,step.picked⟩
  · exact fun _ nzero heq => nzero (step.dead heq)
  · exact fun i j => step.preserve (A i) (A j)
  · intro i hi
    rw [hv]
    exact step.consumed nzv p.killV hi
  · intro i hi
    rw [hw]
    exact step.consumed nzw p.killW hi

end Progress


section Origin
variable [DecidableEq S]

/-- Fixed coordinates retain the old source IDs. Consumed sources give
zero vectors, which implements restriction by zero padding. -/
def source (K : Type*) [Field K] (active : S → Bool) (i j : S) : K :=
  if active i = true ∧ i = j then 1 else 0

def erase (active : S → Bool) (e f i : S) : Bool :=
  if i = e ∨ i = f then false else active i

theorem source_live (K : Type*) [Field K] (active : S → Bool) (i : S) :
    source K active i ≠ 0 ↔ active i = true := by
  constructor
  · intro ne
    by_contra no
    exact ne (by funext j; simp [source,no])
  · intro yes eq
    have h := congrFun eq i
    simp [source,yes] at h

theorem source_pair (K : Type*) [Field K] {active : S → Bool} {i j : S}
    (hi : active i = true) (hj : active j = true) (ne : i ≠ j) :
    Independent (source K active i) (source K active j) :=
  ⟨i,j,by simp [source,hi,hj,ne]⟩

theorem beginStep (K : Type*) [Field K] {active : S → Bool} {e f : S}
    (he : active e = true) (hf : active f = true) (ne : e ≠ f) :
    Progress (source K active) (source K (erase active e f)) e f := by
  have old (i : S) (hi : source K (erase active e f) i ≠ 0) :
      active i = true ∧ i ≠ e ∧ i ≠ f := by
    have hp := (source_live _ _ _).mp hi
    unfold erase at hp
    split at hp
    · contradiction
    · rename_i hn
      exact ⟨hp,not_or.mp hn⟩
  constructor
  · exact source_pair K he hf ne
  · exact fun i hi => (source_live _ _ _).mpr (old _ hi).1
  · intro i j ij
    apply source_pair K (old _ (liveLeft ij)).1 (old _ (liveLeft (swap ij))).1
    rintro rfl
    exact (independent_iff _ _).mp ij (fun a b => mul_comm _ _)
  · exact fun i hi => source_pair K (old _ hi).1 he (old _ hi).2.1
  · exact fun i hi => source_pair K (old _ hi).1 hf (old _ hi).2.2

end Origin

variable {F : Type*} [Field F]

/-- Scalar extension is used only to justify the formal variables.
The numerical two-row update itself is performed over the base field. -/
def Pivot.map (p : Pivot R F) (σ : F →+* K) : Pivot R K where
  e := p.e
  f := p.f
  v := σ ∘ p.v
  w := σ ∘ p.w
  ok := by
    simp only [Cross, Function.comp_apply, ← map_mul, ne_eq, σ.injective.eq_iff]
    exact p.ok

theorem Pivot.map_update (p : Pivot R F) (σ : F →+* K) (c : R → F) :
    (p.map σ).update (σ ∘ c) = σ ∘ p.update c := by
  funext i
  simp [Pivot.map,Pivot.update,Pivot.left,Pivot.right,Pivot.det]

theorem nextLevel [Fintype R] (p : Pivot R F) (σ : F →+* K)
    {r n : R → S → K} (h : Progress r n p.e p.f)
    (A : J → R → F) {v w : J} (hv : A v = p.v) (hw : A w = p.w) :
    Progress (fun j => pass r (σ ∘ A j)) (fun j => pass n (σ ∘ p.update (A j))) v w := by
  have step : Progress r n (p.map σ).e (p.map σ).f := h
  have hh := Progress.advance (p := p.map σ) step (fun j => σ ∘ A j)
    (v := v) (w := w) (by rw [hv]; rfl) (by rw [hw]; rfl)
  simpa only [Pivot.map_update] using hh

section Tower

/-- A successful stack requires only a pair of live distinct sources at
the bottom and one nonzero *numerical* minor at every layer. -/
inductive Round (F S : Type) [Field F] [DecidableEq S] :
    {R K : Type} → [Field K] → (F →+* K) →
      (R → S → K) → (R → S → K) → R → R → Prop where
  | start {active : S → Bool} {e f : S}
      (he : active e = true) (hf : active f = true) (ne : e ≠ f) :
      Round F S (RingHom.id F) (source F active) (source F (erase active e f)) e f
  | rise {R J K : Type} [Fintype R] [Field K] {σ : F →+* K}
      {r n : R → S → K} (A : J → R → F) (v w : J) (p : Pivot R F)
      (hv : A v = p.v) (hw : A w = p.w)
      (lower : Round F S σ r n p.e p.f) :
      Round F S ((asGeneric R K).comp (MvPolynomial.C.comp σ))
        (fun j => pass r (σ ∘ A j)) (fun j => pass n (σ ∘ p.update (A j))) v w

theorem Round.valid {F S R K : Type} [Field F] [DecidableEq S] [Field K]
    {σ : F →+* K} {r n : R → S → K} {e f : R}
    (run : Round F S σ r n e f) : Progress r n e f := by
  induction run with
  | start he hf ne => exact beginStep _ he hf ne
  | rise A v w p hv hw _ ih => exact nextLevel p _ ih A hv hw

end Tower
end UMP.Root.UnitStep
