import UMP.HIDirtyGain

/-! # The remaining obstructions after peeling the contracted arms -/

namespace UMP.HI
open Dictionary Config Cover Layers Finset Reverse Peel
variable {F V : Type} [Field F] [DecidableEq F] [DecidableEq V] {n r k : ℕ}
    {s : UMP.Selection n} {A : PairMatrix F r n}

/-- A closed subset wholly supported away from the portals, or a subset
which survives every internal equation and reaches a portal. -/
def InnerCore [Fintype V] (M : V → V → F) (D U : Finset V) :=
  ∃ W ⊆ D \ U, W.Nonempty ∧ (Closed (pattern M) D W ∨
    (Closed (pattern M) (D.filter (fun z => ∀ v ∈ U, pattern M z v = 0)) W ∧
      ∃ z ∈ U, ∃ w ∈ W, Adj M z w))

theorem core_iff [Fintype V] (M : V → V → F) (D U : Finset V) :
    InnerCore M D U ↔ Config.interior M D U = false := by
  let B := pattern M
  let I := D \ U
  let safe := D.filter (fun z => ∀ v ∈ U, B z v = 0)
  obtain ⟨m,c,all⟩ := rest_spec B D I
  obtain ⟨m',c',all'⟩ := rest_spec B safe I
  rw [Config.interior,decide_eq_false_iff_not]
  constructor
  · rintro ⟨W,sub,⟨w,mem⟩,hit|⟨hit,z,mz,v,mv,e⟩⟩ ⟨off,empty⟩
    · have h := all W sub hit mem
      exact (notMem_empty _ (empty ▸ h))
    · exact pattern_iff.mpr e (off z mz v (all' W sub hit mv))
  · intro no
    by_cases eq : rest B D I = ∅
    · have fail : ¬∀ z ∈ U, ∀ v ∈ rest B safe I, B z v = 0 := fun h => no ⟨h,eq⟩
      push Not at fail
      obtain ⟨z,mz,v,mv,e⟩ := fail
      exact ⟨_,m',⟨_,mv⟩,.inr ⟨c',_,mz,_,mv,pattern_iff.mp e⟩⟩
    · exact ⟨_,m,nonempty_iff_ne_empty.mpr eq,.inl c⟩

theorem Bulk.dry.inner (h : Bulk.dry A s k) :
    ∃ t j x y, (execute A s (2*n+r) k).1 = .hit t j x y ∧
      4*j+6 ≤ (t.path x).length + (t.path y).length ∧
      ¬ Independent A (project s t x y) ∧
      InnerCore t.A (footprint t x y) (portals t x y) := by
  obtain ⟨t,j,x,y,hit,len,bad,_⟩ := h.on_path
  refine ⟨t,j,x,y,hit,len,bad,(core_iff _ _ _).mpr (Bool.eq_false_iff.mpr ?_)⟩
  intro ok
  exact bad (fringe_shortest h.1 (Nat.le_add_right _ _) hit ok).1.1

end UMP.HI
