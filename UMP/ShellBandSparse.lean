import UMP.ShellBandCount
import UMP.ShellTreeBasis

/-!
# Two physical coordinates suffice for a signed direction

The proof counts **positions**, not just records. A nonsingular test
has exactly two positions of grade f above the middle, or two ends of
one middle record. A child exit at f forces a private entrance among
those two positions by prefix closure. Its visible vector vanishes.
Direct records may be encoded as one-step chains with coordinate axes
at both ends. No bound on the support of an arbitrary cofactor is used.
-/

namespace UMP.Shell.Chain.Band
open Sum Finset Matrix

variable {P K W F X : Type} {h p f : ℕ} {k : P → K} {t : P → ℕ} {start : K → ℕ}

/-- The two positions of the same middle record are distinct here. -/
def grade (k : P → K) (t : P → ℕ) (start : K → ℕ) (d : ℕ) : P ⊕ P → ℕ
  | inl x => d - (start (k x) + t x)
  | inr x => start (k x) + t x + 1

/-- Private entrances contribute nothing to a test. -/
def visible [Zero F] (k : P → K) (t : P → ℕ) (bud : K → W → F)
    (exit : P → W → F) : P ⊕ P → W → F
  | inl x => if t x = 0 then bud (k x) else 0
  | inr x => exit x

/-- A suppressed axis is allowed. -/
def Axis [Zero F] (v : W → F) : Prop := ∃ i, ∀ z, v z ≠ 0 → z = i

/-- This is the support predicate used in the sparse stage basis. -/
def Two [Zero F] (v : W → F) : Prop := ∃ i j, ∀ z, v z ≠ 0 → z = i ∨ z = j

theorem Axis.two [Zero F] {v : W → F} (a : Axis v) : Two v := by
  obtain ⟨i,b⟩ := a
  exact ⟨i,i,fun z nz => Or.inl (b z nz)⟩

theorem Axis.entrance [Zero F] {bud : K → W → F} {exit : P → W → F}
    (a : ∀ i, Axis (bud i)) (x : P) : Axis (visible k t bud exit (inl x)) := by
  obtain ⟨i,hi⟩ := a (k x)
  refine ⟨i,?_⟩
  simp only [visible]
  split
  · exact hi
  · simp

/-- In particular every forward candidate (a single visible low end)
has at most two coordinates, even before completing its path. -/
theorem position [Zero F] {bud : K → W → F} {exit : P → W → F}
    (a : ∀ i, Axis (bud i)) (w : ∀ i, Two (exit i)) (x : P ⊕ P) :
    Two (visible k t bud exit x) := by
  cases x with
  | inl i => exact (Axis.entrance a i).two
  | inr i => exact w i

/-- If a child ends at f, the reflected step is present. The deadline
gap puts it at step at least two (steps are numbered from zero).
When f=h+1, the record itself supplies the private entrance. -/
theorem private_at (hp : Prefix k t) (high : h < f) {r : P}
    (endAt : grade k t start (2*h+1) (inr r) = f)
    (cap : f + start (k r) + 2 ≤ 2*h+1) :
    ∃ q, k q = k r ∧ 2 ≤ t q ∧
      grade k t start (2*h+1) (inl q) = f ∧ (f = h+1 ↔ q = r) := by
  change start (k r) + t r + 1 = f at endAt
  by_cases mid : f = h+1
  · refine ⟨r,rfl,by omega,?_,by simp [mid]⟩
    simp only [grade]
    omega
  obtain ⟨q,hq,tq⟩ := Prefix.earlier k t hp r (2*h+1-f-start (k r)) (by omega)
  refine ⟨q,hq,by omega,?_,iff_of_false mid (fun eq => ?_)⟩
  · simp only [grade,hq]
    omega
  · subst q
    omega

variable [Field F] [Fintype P] [DecidableEq P] [DecidableEq K]
    {outside : Bool → ℕ} {A : Matrix (K ⊕ P ⊕ Bool) (K ⊕ P ⊕ Bool) F}

/-- With both endpoints marked separately, there are exactly two
positions of grade f. This includes the central case. -/
theorem high_count (bound : ∀ r, start (k r) + t r ≤ 2*h+1)
    (tight : Complementary (2*h+1) (staticAge k t start outside (2*h+1)) A)
    (ps : outside false = p) (qs : outside true = 2*h+1-f)
    (ph : p ≤ h) (cap : f ≤ 2*h+1-p)
    (nz : (expanded k t A).det ≠ 0) (high : h < f) :
    (univ.filter fun x => grade k t start (2*h+1) x = f).card = 2 := by
  let i : P → V P Bool := inl
  let j : P → V P Bool := fun r => inr (inl r)
  let s : Bool → V P Bool := fun u => inr (inr u)
  let g := age k t start outside (2*h+1)
  have pair (r) : g (i r) + g (j r) = 2*h+1+1 := unit_length bound r
  have index : Sum.elim i (Sum.elim j s) = id := by
    funext x
    rcases x with _|_|_ <;> rfl
  have test := (expand_tight bound tight).band_high i j s pair
    (p := p) (f := f) ps qs ph cap (by rw [index,submatrix_id_id]; exact nz) high
  have count : (univ.filter fun x => grade k t start (2*h+1) x = f).card =
      Fintype.card {r // min (g (i r)) (g (j r)) = 2*h+1+1-f} *
        (if f = h+1 then 2 else 1) := by
    rw [card_filter,Fintype.sum_sum_type,← sum_add_distrib,
      Fintype.card_subtype,card_filter,sum_mul]
    apply sum_congr rfl
    intro r _
    have eq := pair r
    change (if g (i r) = f then 1 else 0) + (if g (j r) = f then 1 else 0) = _
    split_ifs <;> omega
  rw [count]
  by_cases mid : f = h+1
  · rw [ite_eq_left mid,show 2*h+1+1-f = h+1 by omega,test.2]
  · rw [ite_eq_right mid,test.1 _ (by omega)]
    split_ifs <;> omega

variable {bud : K → W → F} {exit : P → W → F}

section
variable (bound : ∀ r, start (k r) + t r ≤ 2*h+1)
    (tight : Complementary (2*h+1) (staticAge k t start outside (2*h+1)) A)
    (ps : outside false = p) (qs : outside true = 2*h+1-f)
    (ph : p ≤ h) (cap : f ≤ 2*h+1-p)
    (nz : (expanded k t A).det ≠ 0) (high : h < f)
    (first : ∀ i, Axis (bud i))
    (room : ∀ r, ¬Axis (exit r) → grade k t start (2*h+1) (inr r) = f →
      f + start (k r) + 2 ≤ 2*h+1)
    (width : ∀ r, Two (exit r))

include bound tight ps qs ph cap nz high first room

/-- A genuinely two-coordinate position forces the other position
at that grade to be invisible. No distinct-record assumption is needed. -/
theorem other_zero {x y : P ⊕ P} (hx : grade k t start (2*h+1) x = f)
    (hy : grade k t start (2*h+1) y = f) (diff : x ≠ y)
    (wide : ¬Axis (visible k t bud exit x)) : visible k t bud exit y = 0 := by
  cases x with
  | inl r => exact (wide (Axis.entrance first r)).elim
  | inr r =>
    obtain ⟨q,_,laterQ,atQ,_⟩ := private_at (prefix_of_det k t A nz) high hx (room r wide hx)
    let B := univ.filter fun x => grade k t start (2*h+1) x = f
    have size : B.card = 2 := high_count bound tight ps qs ph cap nz high
    have rest : (B.erase (inr r)).card ≤ 1 := by
      rw [card_erase_of_mem (show inr r ∈ B from mem_filter.mpr ⟨mem_univ _,hx⟩),size]
    have eq : y = inl q := card_le_one_iff.mp rest
      (mem_erase.mpr ⟨Ne.symm diff,mem_filter.mpr ⟨mem_univ _,hy⟩⟩)
      (mem_erase.mpr ⟨by simp,mem_filter.mpr ⟨mem_univ _,atQ⟩⟩)
    rw [eq,visible,ite_eq_right (by omega)]

include width

/-- A single pair of original coordinates works for all coefficients
of the two high ends, including all choices of a common predecessor. -/
theorem support_pair {x y : P ⊕ P} (hx : grade k t start (2*h+1) x = f)
    (hy : grade k t start (2*h+1) y = f) :
    ∃ i j, ∀ z, visible k t bud exit x z ≠ 0 ∨ visible k t bud exit y z ≠ 0 →
      z = i ∨ z = j := by
  by_cases eq : x = y
  · subst y
    obtain ⟨i,j,a⟩ := position (k := k) (t := t) first width x
    exact ⟨i,j,fun z m => a _ (m.elim id id)⟩
  by_cases a : Axis (visible k t bud exit x)
  · by_cases b : Axis (visible k t bud exit y)
    · obtain ⟨i,hi⟩ := a
      obtain ⟨j,hj⟩ := b
      exact ⟨i,j,fun z m => m.imp (hi z) (hj z)⟩
    · have zero := other_zero bound tight ps qs ph cap nz high first room hy hx (Ne.symm eq) b
      obtain ⟨i,j,w⟩ := position (k := k) (t := t) first width y
      rw [zero]
      exact ⟨i,j,fun z m => w _ (m.resolve_left (by simp))⟩
  · have zero := other_zero bound tight ps qs ph cap nz high first room hx hy eq a
    obtain ⟨i,j,w⟩ := position (k := k) (t := t) first width x
    rw [zero]
    exact ⟨i,j,fun z m => w _ (m.resolve_right (by simp))⟩

theorem ray_two (a : P ⊕ P → X → F) (r : TreeBasis.Pick (P ⊕ P) X)
    (hx : grade k t start (2*h+1) r.src = f)
    (hy : grade k t start (2*h+1) r.dst = f) :
    Two (TreeBasis.ray a (visible k t bud exit) r) := by
  obtain ⟨i,j,cover⟩ := support_pair bound tight ps qs ph cap nz high first room width hx hy
  refine ⟨i,j,fun z ne => cover _ ?_⟩
  by_contra! zero
  exact ne (by simp [TreeBasis.ray,zero.1,zero.2])

end
end UMP.Shell.Chain.Band
