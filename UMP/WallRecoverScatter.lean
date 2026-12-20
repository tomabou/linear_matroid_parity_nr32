import UMP.WallRecoverShare
import UMP.WallBandsBucket

/-! # Scatter all physical ends into at most 2l+1 buckets

Forward steps query p+1 through p+l, backward steps query h+1 through
h+l+1. The two intervals may overlap or be separated by an arbitrarily
large gap. The order inside each bucket agrees with the predecessor
tie-breaking order, including for copies of a physical record. -/
namespace UMP.Shell.Chain.Probe.Scatter
open UMP.HI.PhaseLink.Reduced.Static.Stream.Bands

variable {m h p l b : ℕ} {a : Position m → ℕ}
    {F : Type} [Field F] [DecidableEq F]
    {M : Matrix (Position m) (Position m) F}

def key (p h l g : ℕ) :=
  if p < g ∧ g ≤ p+l then g-p-1
  else if h < g ∧ g ≤ h+l+1 then l+(g-h-1)
  else 2*l+1

def index (a : Position m → ℕ) (p h l : ℕ) :=
  Buckets.build (key p h l ∘ a) (2*l+1) (positions m)

def ids (q : Array (List (Position m))) (p h l b : ℕ) :=
  q[key p h l b]?.getD []

theorem total : (∑ i ∈ Finset.range (2*l+1), ((index a p h l)[i]?.getD []).length)
    ≤ 2*m+2 := by
  refine (Buckets.total _ _ _).trans ?_
  simp [positions,two_mul]
  omega

theorem lookup (ok : (p < b ∧ b ≤ p+l) ∨ (h < b ∧ b ≤ h+l+1)) :
    ids (index a p h l) p h l b = indexed a b := by
  have cap : key p h l b < 2*l+1 := by unfold key; split_ifs <;> omega
  rw [ids,index,Buckets.lookup _ _ _ cap,indexed]
  apply List.filter_congr
  intro x _
  rw [Function.comp_apply,Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  unfold key
  split_ifs <;> omega

theorem forward_eq {n : ℕ} (le : n ≤ l) :
    forward M a (ids (index a p h l) p h l) p n = forward M a (indexed a) p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forward,forward,ih (by omega),lookup (Or.inl (by omega))]

theorem backward_eq {n : ℕ} (le : n ≤ l) :
    backward M a (ids (index a p h l) p h l) h n = backward M a (indexed a) h n := by
  induction n with
  | zero => rw [backward,backward,rear,rear,lookup (Or.inr (by omega))]
  | succ n ih =>
    simp only [backward,ih (by omega),
      lookup (p := p) (h := h) (l := l) (b := 2*h+1-(h-(n+1))) (Or.inr (by omega))]

end UMP.Shell.Chain.Probe.Scatter
