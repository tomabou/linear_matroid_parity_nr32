import UMP.UnitContinuation
import UMP.UnitUnified

/-!
# Deterministic unweighted linear matroid parity at scalar unit cost

Over any field, a single tensor suffices for all dimensions. The first
two sweeps compute a dictionary. A dimension test either returns its
mask or passes it to the remaining phases. Over a fixed finite field,
a wrapper retains one representative per distinct ordered pair.
-/
namespace UMP.UnitCost.Complete
open Augment Dictionary Dictionary.Three Root.UnitStep.Stack UnitAlphabet
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r q d m : ℕ} {A : PairMatrix F r n}
    {R : Rect.Seed F q d} {hq : 2 ≤ q} {ε C K : ℝ}

def core (R : Rect.Seed F q d) (hq : 2 ≤ q) : Program F :=
  Prefix.resume R hq (more R hq)

/-- The additive estimate for the core, on the same execution that
produces the mask. -/
def CoreBound (p : Program F) (A : PairMatrix F r n) (m : ℕ) (K ε : ℝ) : Prop :=
  let z := p.run A ()
  z.1.size = n ∧ Optimal A (selected n z.1) ∧
    (z.2:ℝ) ≤ K * (↑(2*n):ℝ) * UnitLater.rankFactor m r ε

theorem CoreBound.solves {p : Program F} (cost : CoreBound p A m K ε)
    (hr : 0 < r) (he : 0 < ε) (pos : 0 < K) :
    Solves p A (K * ((m:ℝ)+1)) ε := by
  have bound := mul_le_mul_of_nonneg_left (UnitLater.rankFactor_le hr he m)
    (show 0 ≤ K * (↑(2*n):ℝ) by positivity)
  exact ⟨cost.1,cost.2.1,cost.2.2.trans (bound.trans_eq (by ring))⟩

/-- `m` controls the proof of the search bound only. The program and
the constant work simultaneously for every such choice. -/
theorem core_uniform (rate : Rate R hq C (ε/2))
    (pos : 0 < C) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ m r n : ℕ, ∀ A : PairMatrix F r n,
      Admissible A → UnitSearch.FitsSize n r m → CoreBound (core R hq) A m K ε := by
  obtain ⟨B,hB,beg⟩ := Prefix.uniform rate pos he
  obtain ⟨L,hL,later⟩ := more_uniform rate pos he
  refine ⟨B+L,by positivity,?_⟩
  intro m r n A ad cap
  obtain ⟨mat,one,three,first⟩ := beg r n A ad
  have start := first.trans (mul_le_mul_of_nonneg_left (UnitLater.rankFactor_base m r ε)
    (show 0 ≤ B * (↑(2*n):ℝ) by positivity))
  unfold CoreBound core
  dsimp only
  rw [add_mul,add_mul]
  rcases Prefix.resume_spec (R := R) (hq := hq) A (more R hq) with
    ⟨_,out,cost⟩ | ⟨endHere,out,cost⟩
  · obtain ⟨_,seg,_,_⟩ := three.1
    obtain ⟨h,eq⟩ := three.2.1
    obtain ⟨sz,opt,price⟩ := later m _ mat.1 ad h eq cap seg.ready
    rw [out]
    have le := Nat.cast_le (α:=ℝ) |>.mpr cost
    rw [Nat.cast_add] at le
    exact ⟨sz,opt,le.trans (add_le_add start price)⟩
  · obtain ⟨sz,_,route⟩ := Handoff.early mat one three endHere
    rw [out]
    exact ⟨sz,route.optimal,((Nat.cast_le.mpr cost).trans start).trans
      (le_add_of_nonneg_right (by unfold UnitLater.rankFactor; positivity))⟩

def program (L : Letters F m) (R : Rect.Seed F q d) (hq : 2 ≤ q) : Program F :=
  Split.wrap L (core R hq)

theorem uniform [Fintype F] (L : Letters F m) (rate : Rate R hq C (ε/2))
    (pos : 0 < C) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ r n : ℕ, ∀ A : PairMatrix F r n,
      Admissible A → Solves (program L R hq) A K ε := by
  obtain ⟨K,hK,h⟩ := core_uniform rate pos he
  refine ⟨K*((m:ℝ)+1)+Split.extra m,by positivity,?_⟩
  intro r n A ad
  have fit := reduced_limit L ad (Split.compression A L)
  have run := h m r _ _ ((Split.compression A L).admissible ad) fit
  exact distinct_spec L _ he (by positivity) ad (run.solves ad.1 he hK)

end UMP.UnitCost.Complete
