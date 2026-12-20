import UMP.UnitFront
import UMP.UnitSecondSpec

/-!
# Both initial sweeps as one uniform expression

The second sweep consumes the output of the first. The maps below are
computed from the restored mask, so the following search does not need
to find the initial basis again. No witness of feasibility is an input.
-/

namespace UMP.UnitCost.Prefix
open Virtual Augment Dictionary Dictionary.Three Root.UnitStep.Stack HI.Carry

variable {F : Type} [Field F] [DecidableEq F] {q k r n : ℕ}
    {R : Rect.Seed F q k} {hq : 2 ≤ q} {B δ : ℝ}

def prepare (R : Rect.Seed F q k) (hq : 2 ≤ q) : Code F Unit (Front.State F) :=
  .both .arg (.pipe (.pipe (.firstPhase R hq) (.secondPhase R hq))
    (.both .arg (.pipe (.pipe .snd .fst) Positions.compact)))

def Matches (v : Batch.Output F r n) (x : Front.State F) : Prop :=
  x.2.1 = UnitFirst.encode v.chosen v.active v.table ∧
  Positions.Valid x.2.1.2.1 r x.2.2 ∧ x.2.2.1 = v.active.card ∧
  x.2.1.1.size = n ∧ selected n x.2.1.1 = v.chosen

theorem restore (A : PairMatrix F r n) (v : Batch.Output F r n)
    (e : (UnitSecond.run R hq r n (UnitOne.run R hq A).1).1 =
      UnitFirst.encode v.chosen v.active v.table) :
    let a := UnitOne.run R hq A
    let b := UnitSecond.run R hq r n a.1
    let z := (prepare R hq).run A ()
    Matches v z.1 ∧ z.2 ≤ a.2 + (b.2 + 40 + 89*r) := by
  let y := (UnitSecond.run R hq r n (UnitOne.run R hq A).1).1.2.1
  have es : y.size = r := by simp [y,e,UnitFirst.encode]
  obtain ⟨valid,cost⟩ := Positions.compact_spec A y
  rw [es] at valid cost
  dsimp only [prepare,Code.run]
  refine ⟨⟨e,valid,valid.count.trans ?_,?_,?_⟩,?_⟩
  · unfold y
    rw [e]
    exact Front.count_ofFn v.active
  · simp [e,UnitFirst.encode]
  · rw [e]
    exact Front.selected_ofFn _
  · unfold y at cost
    omega

theorem prepare_spec (A : PairMatrix F r n) (ad : Admissible A)
    (t : UnitBatch.Output F r n) (good : UnitBatch.Result A t)
    (e : (UnitOne.run R hq A).1 = UnitFirst.encode t.chosen t.active t.table)
    (rate : Rate R hq B δ) (pos : 0 < B) :
    let v := (opening R hq t.table).1
    let z := (prepare R hq).run A ()
    Matches v z.1 ∧ Batch.Result A t.chosen t.active v ∧
      ((z.2+60:ℕ):ℝ) ≤ ((UnitOne.run R hq A).2:ℝ) + 100312 * longCost n r B δ := by
  obtain ⟨h,eq⟩ := good.2.2
  have second := UnitSecond.run_spec t.table ad h good.2.1 eq rate pos
  rw [← e] at second
  obtain ⟨out,res,work⟩ := second
  obtain ⟨matched,cost⟩ := restore (R := R) (hq := hq) A (opening R hq t.table).1 out
  refine ⟨matched,res,?_⟩
  have up := add_le_add (le_refl ((UnitOne.run R hq A).2:ℝ)) work
  rw [← Nat.cast_add] at up
  exact (Nat.cast_le.mpr (by omega)).trans up

end UMP.UnitCost.Prefix
