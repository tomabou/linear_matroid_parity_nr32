import UMP.RootStackBridge

/-! # Per-panel prices for the same recursive sweep -/

namespace UMP.Root.UnitStep.Stack

variable {F K R S T X M J : Type} [Field F] [Field K] [DecidableEq X]
    {σ : F →+* K} {d : Device R S T M}
    {r : M → R → X → K} {ok : M → S → Prop}
    {chain : M → R → R → T → Prop} {trace : M → R → R → T → S → Prop}

theorem Model.history (h : Model σ d r ok chain trace)
    {m n : M} {ps : List (Path R T)} (run : Steps d chain m ps n) :
    History R X K ps.length (r m) := by
  induction run with
  | done => exact .empty _
  | more yes _ ih =>
    exact .step (h.next _ _ _ _ _ (h.fresh _) yes).1.valid ih

variable [Fintype R] [DecidableEq R]

/-- This bounds precisely the counter maintained by the algorithm. -/
def Meter (d : Device R S T M) (chain : M → R → R → T → Prop) (bill : ℕ) : Prop :=
  ∀ m ps n, Steps d chain m ps n →
    credit (d.snap m) (id,d.init) +
      ps.length * ((d.snap m).cap + (d.snap m).toll) ≤ bill

private theorem id_bound (R : Type) [Fintype R] [DecidableEq R] :
    numClasses (id : R → R) ≤ Fintype.card R :=
  (Finset.card_image_le).trans (Finset.card_univ.le)

theorem origin_meter [Fintype X] : Meter origin Base (2 * Fintype.card X) (M := X → Bool) := by
  intro m ps n run
  have hist := ((origin_model ℚ X).history run).capacity
  have := id_bound X
  simp [credit,origin,start]
  omega

variable [DecidableEq F] {xs : List R}

theorem Steps.lower {m n : Panel J R F M} {ps : List (Path J (Path R T))}
    (run : Steps (d.rise xs) (fun z => Chain z.1 (chain z.2)) m ps n) :
    Steps d chain m.2 (ps.map Prod.snd) n.2 := by
  induction run with
  | done => exact .done _
  | more yes _ ih =>
    simp only [List.map_cons]
    exact .more yes.2 ih

/-- Each extra rectangle pays at most twice its per-opening price
per target ID. No multiplicative factor depending on depth. -/
theorem Meter.rise {bill : ℕ} (low : Meter d chain bill) (h : Model σ d r ok chain trace)
    (J : Type) [DecidableEq J] [Fintype J] (xs : List R) (covers : ∀ i, i ∈ xs) :
    Meter (d.rise (F := F) (J := J) xs) (fun z => Chain z.1 (chain z.2))
      (bill + 2 * Fintype.card J * (4*xs.length + Fintype.card R + 1)) := by
  intro m ps n run
  have limit := ((h.rise J xs covers).history run).capacity
  have pay := low _ _ _ run.lower
  rw [List.length_map] at pay
  have le : numClasses (id : J → J) + ps.length ≤ 2 * Fintype.card J := by
    have := id_bound J
    omega
  have bound := Nat.mul_le_mul_right (4*xs.length + Fintype.card R + 1) le
  rw [Nat.add_mul] at bound
  simp only [Device.rise,Engine.step,credit] at pay ⊢
  rw [Nat.mul_add ps.length (4*xs.length + Fintype.card R + 1)]
  omega

omit [DecidableEq F] in
theorem Meter.phase {bill : ℕ} (budget : Meter d chain bill)
    (h : Model σ d r ok chain trace) (qs : List (R × R)) (m : M) :
    (Stack.phase d qs m).visits ≤ bill := by
  obtain ⟨_,run,_,_,bound⟩ := h.phase qs m
  exact bound.trans (budget _ _ _ run)

end UMP.Root.UnitStep.Stack
