import UMP.UnitFirstRead

/-! # First nonzero singleton per pair, in fixed pseudocode

The scan skips inactive singleton rows. A successful search records
the side and the coefficient directly, then terminates. All columns
share the same dictionary input and the results are materialized once.
-/
namespace UMP.UnitFirst
open UnitCost Dictionary Dictionary.Three Finset
variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ}
    {s : Selection n} {Z : Finset (Fin r)}

/-- A tabulation rule for the existing Code interpreter. The bound is
the sum of the actual body's local bounds, including inactive slots. -/
theorem tab_bound {X Y : Type} (A : PairMatrix F r n) (x : X)
    (dim : Code F X ℕ) (body : Code F (X × ℕ) Y)
    {m : ℕ} (size : dim.run A x = (m,1))
    (out : Fin m → Y) (work : Fin m → ℕ)
    (cell : ∀ i : Fin m, (body.run A (x,i.val)).1 = out i ∧
      (body.run A (x,i.val)).2 ≤ work i) :
    let z := (Code.tab dim body).run A x
    z.1 = Array.ofFn out ∧ z.2 ≤ 3+∑ i : Fin m, (work i+3) := by
  rw [Code.run,size]
  simp only [build]
  constructor
  · exact congrArg Array.ofFn (funext fun i => (cell i).1)
  · rw [← Fin.sum_univ_eq_sum_range,← Nat.add_assoc]
    exact Nat.add_le_add_left (sum_le_sum fun i _ =>
      Nat.add_le_add_right (cell i).2 _) _

private def quotient : Code F (F × F) (Bool × F) :=
  .branch (.pipe .fst .isZero)
    (.both (.bit false) (.scalar 0))
    (.both (.bit true)
      (.pipe (.both (.scalar 0) (.pipe (.both .snd .fst) .div)) .sub))

private def columnTest : Code F ((Encoded F × ℕ) × ℕ) (Bool × F) :=
  let active : Code F ((Encoded F × ℕ) × ℕ) Bool :=
    .pipe (.both (.both (.pipe (.pipe .fst .fst) (.pipe .snd .fst)) .snd) (.bit false)) .read
  let ask : Code F ((Encoded F × ℕ) × ℕ) (Query F) :=
    .both (.pipe .fst .fst)
      (.both (.both (.bit false) (.both .snd (.bit false))) (.pipe .fst .snd))
  .branch active (.pipe (.pipe ask readBoth) quotient) (.both (.bit false) (.scalar 0))

private def step : Code F (((Encoded F × ℕ) × ℕ) × Bool × F) ((Bool × F) × Bool) :=
  .pipe (.pipe .fst columnTest) (.both .arg .fst)

private def hit (T : Stored.Packed F s Z) (j : Fin n) (i : Fin r) : Bool × F :=
  if h : i ∈ Z then
    let z : Index s Z := .inr ⟨i,h⟩
    let a := Stored.unpack T z (j,false)
    if a = 0 then (false,0)
    else (true,-(Stored.unpack T z (j,true)/a))
  else (false,0)

private theorem step_spec (A : PairMatrix F r n) (T : Stored.Packed F s Z) (j : Fin n) (i : Fin r) :
    let z := step.run A (((encode s Z T,j.val),i.val),(false,0))
    z.1 = (hit T j i,(hit T j i).1) ∧ z.2 ≤ 100 := by
  by_cases h : i ∈ Z
  · have value := readBoth_run A T (.inr ⟨i,h⟩) j
    simp only [key,encode] at value
    by_cases b : Stored.unpack T (.inr ⟨i,h⟩) (j,false) = 0 <;>
      simp [step,columnTest,Code.run,encode,h,hit,value,quotient,b]
  · simp [step,columnTest,Code.run,encode,h,hit]

def coefficient : Code F (Encoded F × ℕ) (Bool × F) :=
  .untilStop .rows (.both (.bit false) (.scalar 0)) step

def choices : Code F (Encoded F) (Array (Bool × F)) :=
  .tab .pairs coefficient

private theorem coeff_loop (A : PairMatrix F r n) (T : Stored.Packed F s Z) (j : Fin n)
    (xs : List (Fin r)) :
    let z := stopping (fun i d => step.run A (((encode s Z T,j.val),i),d))
      (xs.map Fin.val) (false,0)
    z.1 = Three.choose (xs.filterMap (CostSets.select Z))
      (fun x => Stored.unpack T (.inr x) (j,false))
      (fun x => Stored.unpack T (.inr x) (j,true)) ∧ z.2 ≤ 1 + 103*xs.length := by
  induction xs with
  | nil => simp [stopping,Three.choose]
  | cons i xs ih =>
    obtain ⟨v,c⟩ := step_spec A T j i
    simp only [List.map_cons,stopping,v,List.length_cons]
    by_cases h : i ∈ Z
    · by_cases b : Stored.unpack T (.inr ⟨i,h⟩) (j,false) = 0
      · simp [hit,h,b,CostSets.select,Three.choose] at ih ⊢
        exact ⟨ih.1,by omega⟩
      · simp [hit,h,b,CostSets.select,Three.choose]
        omega
    · simp [hit,h,CostSets.select]
      exact ⟨ih.1,by omega⟩

theorem coefficient_spec (A : PairMatrix F r n) (T : Stored.Packed F s Z) (j : Fin n) :
    let z := coefficient.run A (encode s Z T,j.val)
    z.1 = choice (Stored.unpack T) j ∧ z.2 ≤ 6+103*r := by
  have k := coeff_loop A T j (List.finRange r)
  have indices : (List.finRange r).map Fin.val = List.range r := by
    apply List.ext_getElem <;> simp
  rw [indices,CostSets.select_sorted,List.length_finRange] at k
  simp only [coefficient,Code.run,choice]
  exact ⟨k.1,by omega⟩

theorem choices_spec (A : PairMatrix F r n) (T : Stored.Packed F s Z) :
    let z := choices.run A (encode s Z T)
    z.1 = Array.ofFn (choice (Stored.unpack T)) ∧ z.2 ≤ 3+n*(9+103*r) := by
  have h := tab_bound A (encode s Z T) .pairs coefficient (m := n) rfl
    (choice (Stored.unpack T)) (fun _ => 6+103*r) (coefficient_spec A T)
  simpa [choices, Nat.add_right_comm 6 _ 3] using h

end UMP.UnitFirst
