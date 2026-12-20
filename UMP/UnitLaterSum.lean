import UMP.UnitLater
import UMP.UnitRestoreLoop

/-! # Sum the actual comparison multipliers along one augmenting route -/
namespace UMP.UnitLater
open UnitSearch UnitRoot HI HI.Config HI.Reverse HI.PhaseLink Dictionary Cover Augment Layers
open HI.Face.Stair.Logged Root.UnitStep.Stack
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r a f q d m : ℕ} {s : Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}
    {δ C : ℝ} (seed : Rect.Seed F q d) (hq : 2 ≤ q)
open Real Finset

noncomputable def multipliers (l : List Charge) :=
  (l.map fun p => UnitBand.multiple p.gains).sum

theorem multipliers_le {l : List Charge} {len : ℕ → ℕ} {limit : ℕ}
    (meter : Aligned n r C δ l len limit a f) (hr : 0 < r)
    (size : limit ≤ r) (deficit : Cost.Deficit r len) :
    multipliers l ≤ 3*√(r:ℝ)*Cost.logFactor r := by
  let G := fun b => UnitBand.multiple (Cost.multiplicity r len b)
  have nd : (l.map Charge.distance).Nodup := by
    have eq : l.map Charge.distance = (l.map Charge.layer).map (fun i => 2*i+1) := by
      rw [List.map_map]
      rfl
    rw [eq]
    exact meter.unique.map (by intro i j e; dsimp at e; omega)
  have sub : (l.map Charge.distance).toFinset ⊆ Cost.short r := by
    intro d md
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp md)
    exact (meter.bills p mp).1
  calc
    _ ≤ ((l.map Charge.distance).map G).sum := by
      rw [List.map_map]
      exact List.sum_le_sum (fun p m => Real.sqrt_le_sqrt
        (add_le_add_right (Nat.cast_le.mpr (meter.multiplicity size m)) _))
    _ = ∑ d ∈ (l.map Charge.distance).toFinset, G d := (List.sum_toFinset G nd).symm
    _ ≤ ∑ d ∈ Cost.short r, G d :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => zero_le_one.trans (UnitBand.one_le _))
    _ ≤ _ := Cost.root_sum_bound hr deficit

end UMP.UnitLater
