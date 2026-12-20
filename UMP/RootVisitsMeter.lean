import UMP.RootVisits

/-! # A certified visit count for a stack of arbitrary depth

This accounts for the very same numerical sweep that returns the list
of successful paths and the negative certificate at the final table.
-/

namespace UMP.Root.UnitStep.Stack.Tower
open Finset Shell.Chain

variable {F U X J : Type} [Field F] [DecidableEq X] [Fintype J] [DecidableEq J]

structure Sound (a k : ℕ) (g : U → ℕ) (b : Tower F U X J) (cost : ℕ) : Prop where
  panels : Panels a k g b.d b.grid b.rel b.base b.chain
  model : ∃ (K : Type) (_ : Field K) (σ : F →+* K) (r : b.M → J → X → K)
    (ok : b.M → b.S → Prop) (trace : b.M → J → J → b.T → b.S → Prop),
    Model σ b.d r ok b.chain trace
  meter : Meter b.d b.chain cost
  loaded : ∀ D active, b.rel D (b.load D active)
  mask : ∀ D active, b.mask (b.load D active) = active

variable (R : ℕ → Type) [∀ j, DecidableEq (R j)] [∀ j, Fintype (R j)]

def bill (k : ℕ) := 2 * Fintype.card (R 0) +
  ∑ j : Fin k, 2 * Fintype.card (R (j.val+1)) * (5 * Fintype.card (R j.val) + 1)

omit [∀ j, DecidableEq (R j)] in
private theorem bill_step (k : ℕ) :
    bill R (k+1) = bill R k + 2 * Fintype.card (R (k+1)) *
      (4 * Fintype.card (R k) + Fintype.card (R k) + 1) := by
  unfold bill
  rw [Fin.sum_univ_castSucc,← Nat.add_assoc]
  simp only [Fin.val_castSucc,Fin.val_last]
  rw [show 5 * Fintype.card (R k) = 4 * Fintype.card (R k) + Fintype.card (R k) by omega]

variable {a : ℕ} {g : U → ℕ} (x : ∀ j, R j → U) (y : ∀ j, R (j+1) → U)
    (order : ∀ j, List (R j))

variable (F) [DecidableEq F] in
theorem sound (hx : ∀ j, j ≤ a → ∀ u, g (x j u) = j)
    (hy : ∀ j, j ≤ a → ∀ u, g (y j u) = 2*a+1-j)
    (rows : ∀ j, j ≤ a → (order j).Nodup ∧ ∀ u, u ∈ order j)
    (k : ℕ) (hk : k ≤ a+1) :
    Sound a k g (build F R x y order k) (bill R k) := by
  induction k with
  | zero =>
    refine ⟨seed_panels a g (x 0),⟨F,_,_,_,_,_,origin_model F (R 0)⟩,?_,
      fun _ _ => trivial,fun _ _ => rfl⟩
    rw [show bill R 0 = 2 * Fintype.card (R 0) by simp [bill]]
    exact origin_meter
  | succ k ih =>
    have ka : k ≤ a := by omega
    obtain ⟨nd,all⟩ := rows k ka
    have len : (order k).length = Fintype.card (R k) := by
      rw [← List.toFinset_card_of_nodup nd,show (order k).toFinset = univ from
        Finset.eq_univ_iff_forall.mpr fun u => List.mem_toFinset.mpr (all u),card_univ]
    obtain ⟨panels,⟨K,field,σ,dir,ok,tr,h⟩,meter,loaded,mask⟩ := ih (by omega)
    refine ⟨panels.add ka _ _ (hx k ka) (hy k ka) (order k),
      ⟨_,_,_,_,_,_,h.rise (R (k+1)) (order k) all⟩,?_,
      fun D z => ⟨loaded D z,fun _ _ => rfl⟩,mask⟩
    have pay := meter.rise h (R (k+1)) (order k) all
    rw [len] at pay
    rw [bill_step]
    exact pay

variable {b : Tower F U X J} {cost : ℕ}

/-- In particular the same cost applies to any list of central pairs. -/
theorem Sound.listed (h : Sound a (a+1) g b cost) (D : Matrix U U F)
    (tight : Complementary (2*a+1) g D) (skew : ∀ u v, D u v = -D v u)
    (active : X → Bool) (qs : List (J × J)) :
    let m := b.load D active
    let z := phase b.d qs m
    let E := applyAll a b.grid D z.pivots
    b.mask m = active ∧ (z.pivots.map Prod.fst).Sublist qs ∧
      Steps b.d b.chain m z.pivots z.table ∧ b.rel E z.table ∧
      (¬ ∃ p, Candidate (Minor b.grid a E (b.base z.table)) qs p) ∧
      z.visits ≤ cost := by
  obtain ⟨K,field,σ,dir,ok,tr,model⟩ := h.model
  exact ⟨h.mask D active,h.panels.listed_phase model h.meter (h.loaded D active) tight skew qs⟩

end UMP.Root.UnitStep.Stack.Tower
