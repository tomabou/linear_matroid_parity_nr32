import UMP.UnitFirstChoice

/-! # Fixed pseudocode for the entries of both length-three rectangles -/
namespace UMP.UnitFirst
open UnitCost Dictionary Dictionary.Three Dictionary.Three.Batch
variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ}
    {s : Selection n} {Z : Finset (Fin r)}

abbrev Prepared (F : Type) := Encoded F × Array (Bool × F)
abbrev RequestCell (F : Type) := (Prepared F × ℕ) × ℕ
abbrev DataCell (F : Type) := (F × F) × Bool × F

def prepared (T : Stored.Packed F s Z) : Prepared F :=
  (encode s Z T,Array.ofFn (choice (Stored.unpack T)))

private def fetch (real side : Bool) : Code F (RequestCell F) (DataCell F) :=
  let q : Code F (RequestCell F) (Query F) :=
    .both (.pipe (.pipe .fst .fst) .fst)
      (.both (.both (.bit real) (.both (.pipe .fst .snd) (.bit side))) .snd)
  .both (.pipe q readBoth)
    (.pipe (.both (.both (.pipe (.pipe .fst .fst) .snd) .snd)
      (.both (.bit false) (.scalar 0))) .read)

private theorem fetch_spec (A : PairMatrix F r n) (T : Stored.Packed F s Z)
    (i : Index s Z) (j : Fin n) :
    let z := (fetch (key i).1 (key i).2.2).run A ((prepared T,(key i).2.1),j.val)
    z.1 = ((Stored.unpack T i (j,false),Stored.unpack T i (j,true)),
      choice (Stored.unpack T) j) ∧ z.2 ≤ 100 := by
  have e := readBoth_run A T i j
  rcases i with ⟨x,b⟩|z <;> simp only [key] at e <;> simp [fetch,key,Code.run,prepared,e]

private def takeSide (flip : Bool) : Code F (DataCell F) F :=
  if flip then
    .branch (.pipe .snd .fst) (.pipe .fst .fst) (.pipe .fst .snd)
  else
    .branch (.pipe .snd .fst) (.pipe .fst .snd) (.pipe .fst .fst)

private def shear : Code F (DataCell F) F :=
  let correction : Code F (DataCell F) F :=
    .pipe (.both (.pipe .snd .snd) (takeSide true)) .mul
  .pipe (.both (.scalar 0) (.pipe (.both (takeSide false) correction) .add)) .sub

private def upper (b : Bool) : Code F (RequestCell F) F :=
  .pipe (fetch true b) shear

def upperCell : Code F (RequestCell F) (F × F) :=
  .both (upper false) (upper true)

def lowerCell : Code F (RequestCell F) F :=
  .pipe (fetch false false) (takeSide true)

def upperValue (T : Stored.Packed F s Z) (i : ↥s) (j : Fin n) (b : Bool) : F :=
  let q := choice (Stored.unpack T) j;
  -(Stored.unpack T (.inl (i,b)) (j,q.1) + q.2*Stored.unpack T (.inl (i,b)) (j,!q.1))

def lowerValue (T : Stored.Packed F s Z) (x : ↥Z) (j : Fin n) : F :=
  Stored.unpack T (.inr x) (j,!(choice (Stored.unpack T) j).1)

private theorem upper_spec (A : PairMatrix F r n) (T : Stored.Packed F s Z)
    (i : ↥s) (j : Fin n) (b : Bool) :
    let z := (upper b).run A ((prepared T,i.val.val),j.val)
    z.1 = upperValue T i j b ∧ z.2 ≤ 150 := by
  obtain ⟨e,c⟩ := fetch_spec A T (.inl (i,b)) j
  simp only [key] at e c
  cases h : (choice (Stored.unpack T) j).1 <;>
    simp [upper,Code.run,e,shear,takeSide,upperValue,h] <;> omega

theorem upperCell_spec (A : PairMatrix F r n) (T : Stored.Packed F s Z)
    (i : ↥s) (j : Fin n) :
    let z := upperCell.run A ((prepared T,i.val.val),j.val)
    z.1 = (upperValue T i j false,upperValue T i j true) ∧ z.2 ≤ 301 := by
  obtain ⟨e,c⟩ := upper_spec A T i j false
  obtain ⟨f,d⟩ := upper_spec A T i j true
  simp only [upperCell,Code.run,e,f,true_and]
  omega

theorem lowerCell_spec (A : PairMatrix F r n) (T : Stored.Packed F s Z)
    (x : ↥Z) (j : Fin n) :
    let z := lowerCell.run A ((prepared T,x.val.val),j.val)
    z.1 = lowerValue T x j ∧ z.2 ≤ 110 := by
  obtain ⟨e,c⟩ := fetch_spec A T (.inr x) j
  simp only [key] at e c
  cases h : (choice (Stored.unpack T) j).1 <;>
    simp [lowerCell,Code.run,e,takeSide,lowerValue,h] <;> omega

end UMP.UnitFirst
