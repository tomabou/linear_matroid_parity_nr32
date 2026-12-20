import UMP.RootStackBound

/-! # The central list scanned by a recursive panel phase -/
namespace UMP.Root.UnitStep.Stack
open Shell.Chain Matrix
variable {F K R S T X M U : Type} [Field F] [Field K]
    [DecidableEq R] (d : Device R S T M)

theorem sweep_pivots_sublist (qs : List (R × R)) (m : M) (q : Engine R S T)
    (s : Registry R S) :
    ((sweep d qs m q s).pivots.map Prod.fst).Sublist qs := by
  induction qs generalizing m q s with
  | nil => exact .slnil
  | cons pair qs ih =>
    obtain ⟨i,j⟩ := pair
    rw [sweep]
    dsimp only
    cases (openPair q i j s).out
    · exact List.Sublist.cons _ (ih _ _ _)
    · exact List.Sublist.cons_cons _ (ih _ _ _)

theorem stack_pivots_mem (qs : List (R × R)) (m : M) {p : Path R T}
    (hp : p ∈ (phase d qs m).pivots) : p.1 ∈ qs :=
  (sweep_pivots_sublist d qs m (d.snap m) (id,d.init)).subset
    (List.mem_map.mpr ⟨p,hp,rfl⟩)

variable {d} [Fintype R] [DecidableEq X] {σ : F →+* K}
    {directions : M → R → X → K} {valid : M → S → Prop}
    {record : M → R → R → T → S → Prop} {chain : M → R → R → T → Prop}

variable {a : ℕ} {g : U → ℕ} {b : Grid R T U}
    {rel : Matrix U U F → M → Prop} {base : M → R → R → T → Prop}

/-- One execution gives the ordered central IDs, successful chain,
final negative test, and visit bound including failures. -/
theorem Panels.listed_phase {bill : ℕ}
    (h : Panels a (a+1) g d b rel base chain)
    (model : Model σ d directions valid chain record) (meter : Meter d chain bill)
    {D : Matrix U U F} {m : M} (full : rel D m)
    (tight : Complementary (2*a+1) g D) (skew : ∀ u v, D u v = -D v u)
    (qs : List (R × R)) :
    let z := Stack.phase d qs m
    let E := applyAll a b D z.pivots
    (z.pivots.map Prod.fst).Sublist qs ∧ Steps d chain m z.pivots z.table ∧
      rel E z.table ∧ (¬ ∃ p, Candidate (Minor b a E (base z.table)) qs p) ∧
      z.visits ≤ bill := by
  obtain ⟨ready,stop,_⟩ := h.phase model full tight skew qs
  exact ⟨sweep_pivots_sublist d qs m (d.snap m) (id,d.init),
    (model.phase qs m).2.1,ready,stop,meter.phase model qs m⟩

end UMP.Root.UnitStep.Stack
