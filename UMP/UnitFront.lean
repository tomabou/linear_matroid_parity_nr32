import UMP.UnitPositions
import UMP.UnitOne
import UMP.UnitSelect
import UMP.Layers

/-! # A fixed first stage with an actual residual dictionary

The two arrays of row positions are built inside Code. The values of the
reference sweep and of its completion are used only in the specification.
No set conversion or rank test is used to decide when to return.
-/
namespace UMP.UnitCost.Front
open Virtual Augment Dictionary Root.UnitStep.Stack
variable {F : Type} [Field F] [DecidableEq F] {r n q k : ℕ} {ε C : ℝ}
    {R : Rect.Seed F q k} {hq : 2 ≤ q}

abbrev State (F : Type) := Unit × UnitFirst.Encoded F × Positions.State

def prepare (R : Rect.Seed F q k) (hq : 2 ≤ q) : Code F Unit (State F) :=
  .both .arg (.pipe (.firstPhase R hq)
    (.both .arg (.pipe (.pipe .snd .fst) Positions.compact)))

def finished : Code F (State F) Bool :=
  .pipe (.both (.pipe (.pipe .snd .snd) .fst) (.pipe (.pipe .zero .inc) .inc)) .lt

def mask : Code F (State F) (Array Bool) := .pipe (.pipe .snd .fst) .fst

def resume (R : Rect.Seed F q k) (hq : 2 ≤ q)
    (p : Code F (State F) (Array Bool)) : Program F :=
  .pipe (prepare R hq) (.branch finished mask p)

theorem selected_ofFn (s : Selection n) :
    selected n (Array.ofFn fun i : Fin n => decide (i ∈ s)) = s := by
  ext i
  simp [selected]

theorem count_ofFn (Z : Finset (Fin r)) :
    (Positions.labels (Array.ofFn fun i : Fin r => decide (i ∈ Z)) r).length = Z.card := by
  let b := Array.ofFn fun i : Fin r => decide (i ∈ Z)
  have e : (Positions.labels b r).toFinset = Z.image Fin.val := by
    ext i
    simp only [Positions.labels,List.mem_toFinset,List.mem_filter,List.mem_range,Finset.mem_image]
    constructor
    · rintro ⟨hi,h⟩
      exact ⟨⟨i,hi⟩,by simpa [b,hi] using h,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨j.isLt,by simp [b,j.isLt,hj]⟩
  have nodup : (Positions.labels b r).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup nodup, e,
    Finset.card_image_of_injective _ Fin.val_injective]

def Matches (t : UnitBatch.Output F r n) (x : State F) : Prop :=
  x.2.1 = UnitFirst.encode t.chosen t.active t.table ∧
  Positions.Valid x.2.1.2.1 r x.2.2 ∧ x.2.2.1 = t.active.card ∧
  x.2.1.1.size = n ∧ selected n x.2.1.1 = t.chosen

theorem prepare_spec (A : PairMatrix F r n) (t : UnitBatch.Output F r n)
    (e : (UnitOne.run R hq A).1 = UnitFirst.encode t.chosen t.active t.table) :
    let z := (prepare R hq).run A ()
    Matches t z.1 ∧ z.2 ≤ (UnitOne.run R hq A).2 + (32 + 89*r) := by
  let b := (UnitOne.run R hq A).1.2.1
  have es : b.size = r := by simp [b,e,UnitFirst.encode]
  obtain ⟨v,c⟩ := Positions.compact_spec A b
  rw [es] at v c
  have count := v.count
  dsimp only [prepare,Code.run]
  refine ⟨⟨e,v,count.trans ?_,?_,?_⟩,?_⟩
  · unfold b
    rw [e]
    exact count_ofFn t.active
  · simp [e,UnitFirst.encode]
  · rw [e]
    exact selected_ofFn _
  · unfold b at c
    omega

theorem resume_eq (A : PairMatrix F r n) (p : Code F (State F) (Array Bool)) :
    let z := (prepare R hq).run A ()
    let w := if z.1.2.2.1 < 2 then (z.1.2.1.1,5) else p.run A z.1
    (resume R hq p).run A () = (w.1, z.2 + (13 + w.2 + 1) + 1) := by
  simp only [resume,finished,mask,Code.run]
  generalize (prepare R hq).run A () = x
  by_cases h : x.1.2.2.1 < 2 <;> simp [h]

end UMP.UnitCost.Front
