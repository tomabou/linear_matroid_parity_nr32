import UMP.UnitFirstPack
import UMP.CostSets

/-!
# Passing the packed dictionary between phases

Only the outer vectors and the two masks change representation. A stored
row passes by reference. Its size field separates an absent row (length
zero) from a present one (length n). Thus even all-zero rows can be
recovered when n is positive. Invalid reads and unexpected row lengths
are guarded, so decoding is total on arbitrary input arrays.
-/
namespace UMP.UnitSecond
open UnitFirst CostSets
variable {F : Type} {n r : ℕ} {s : Selection n} {Z : Finset (Fin r)}

structure Input (F : Type) (r n : ℕ) where
  chosen : Selection n
  active : Finset (Fin r)
  table : Stored.Packed F chosen active

private theorem mask_eq (s : Finset (Fin n)) :
    (scatterSet s).1.toArray = Array.ofFn (fun i : Fin n => decide (i ∈ s)) := by
  apply Array.ext (by simp)
  intro i hi hj
  have h : i < n := by simpa using hj
  apply Bool.eq_iff_iff.mpr
  simpa using scatterSet_bit s ⟨i,h⟩

/-- Both masks use the counted clear/scatter loops. For a pair slot,
read its presence tag and two references, branch and write two
references; the shorter singleton case needs only one such reference.
The two loop counters and guards are included. -/
def emit (T : Stored.Packed F s Z) : Encoded F × ℕ :=
  let a := scatterSet s
  let b := scatterSet Z
  let pairs := Array.ofFn fun i => pairValue (T.pairs.get i)
  let singles := Array.ofFn fun x => singleValue (T.singles.get x)
  ((a.1.toArray,b.1.toArray,pairs,singles),
    a.2.length+b.2.length+(2+n*(1+2+1+2+2))+(2+r*(1+1+1+1+2))+4)

theorem emit_spec (T : Stored.Packed F s Z) :
    (emit T).1 = encode s Z T ∧ (emit T).2 ≤ 100*(n+r+1) := by
  simp only [emit,mask_eq,encode,true_and]
  have := scatterSet_le s
  have := scatterSet_le Z
  omega

/-- Scan the bounded range of IDs. Each bit read is guarded. The scan
emits at most one ID per index and the no-duplicates proof is erased. -/
private def members (m : ℕ) (b : Array Bool) : Finset (Fin m) × ℕ :=
  let selected := fun i : Fin m => b[i.val]?.getD false
  let xs := (List.finRange m).filter selected
  (⟨↑xs,List.Nodup.filter selected (List.nodup_finRange m)⟩,2 + m*(2+2+1+1+1))

private theorem members_spec (s : Finset (Fin n)) :
    (members n (Array.ofFn fun i : Fin n => decide (i ∈ s))).1 = s := by
  ext i
  simp [members]

/-- A successful cast only adds a proof of the known length. -/
private def line (n : ℕ) (a : Row F) : Option (Stored.Line F n) × ℕ :=
  if h : a.size = n then (some ⟨a,h⟩,1+1+1) else (none,1+1+1)

private def pair (n : ℕ) (p : Row F × Row F) :
    Option (Stored.Line F n × Stored.Line F n) × ℕ :=
  let x := line n p.1
  let y := line n p.2
  (match x.1,y.1 with
   | some a,some b => some (a,b)
   | _,_ => none, x.2+y.2+2)

private theorem line_eq (a : Option (Stored.Line F n)) (hn : 0 < n) :
    (line n (singleValue a)).1 = a := by
  cases a with
  | none =>
    change (line n (#[] : Row F)).1 = none
    rw [line,dite_eq_right (show (#[] : Row F).size ≠ n from hn.ne)]
  | some a => simp [singleValue,line]

private theorem pair_eq (p : Option (Stored.Line F n × Stored.Line F n)) (hn : 0 < n) :
    (pair n (pairValue p)).1 = p := by
  rcases p with _|⟨x,y⟩
  · have absent : (line n (#[] : Row F)).1 = none := line_eq none hn
    simp only [pairValue,pair,absent]
  · simp [pairValue,pair,line]

private theorem line_cost (n : ℕ) (a : Row F) : (line n a).2 = 3 := by
  unfold line
  split <;> rfl

private theorem pair_cost (n : ℕ) (p : Row F × Row F) : (pair n p).2 = 8 := by
  simp [pair,line_cost]

/-- Decode outer arrays with explicit guarded reads. Each iteration
pays loop control and the writes of the tag and row references. -/
def decode (r n : ℕ) (x : Encoded F) : Input F r n × ℕ :=
  let s := members n x.1
  let Z := members r x.2.1
  let pairs := fun i : Fin n => pair n (x.2.2.1[i.val]?.getD (#[],#[]))
  let singles := fun i : Fin r => line n (x.2.2.2[i.val]?.getD #[])
  let T : Stored.Packed F s.1 Z.1 :=
    ⟨Vector.ofFn fun i => (pairs i).1,Vector.ofFn fun j => (singles j).1⟩
  (⟨s.1,Z.1,T⟩,s.2+Z.2+(2+∑ i : Fin n, ((pairs i).2+2+1+2+3))+
    (2+∑ i : Fin r, ((singles i).2+2+1+1+2))+4)

theorem decode_le (r n : ℕ) (x : Encoded F) : (decode r n x).2 ≤ 100*(n+r+1) := by
  simp [decode,pair_cost,line_cost,members]
  omega

theorem decode_spec (T : Stored.Packed F s Z) (hn : 0 < n) :
    (decode r n (encode s Z T)).1 = ⟨s,Z,T⟩ ∧
    (decode r n (encode s Z T)).2 ≤ 100*(n+r+1) := by
  refine ⟨?_,decode_le _ _ _⟩
  simp only [decode,encode]
  have p : (Vector.ofFn fun i : Fin n =>
      (pair n ((Array.ofFn fun j => pairValue (T.pairs.get j))[i.val]?.getD (#[],#[]))).1)
      = T.pairs := by
    ext i h
    simp [pair_eq _ hn,Vector.get]
  have z : (Vector.ofFn fun i : Fin r =>
      (line n ((Array.ofFn fun j => singleValue (T.singles.get j))[i.val]?.getD #[])).1)
      = T.singles := by
    ext i h
    simp [line_eq _ hn,Vector.get]
  rw [p,z]
  have result (s' : Selection n) (Z' : Finset (Fin r)) (hs : s' = s) (hz : Z' = Z) :
      (⟨s',Z',⟨T.pairs,T.singles⟩⟩ : Input F r n) = ⟨s,Z,T⟩ := by
    subst s' Z'
    rfl
  exact result _ _ (members_spec s) (members_spec Z)

end UMP.UnitSecond
