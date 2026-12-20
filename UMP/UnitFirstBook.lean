import UMP.UnitBatchBook

/-!
# The first phase uses two scans of physical live rows

Every row has its own colour. A row with nonzero determinant against
the first incident row is itself incident and has a different index.
The middle search of the general three-cursor routine is redundant.
The code below keeps the same deterministic ordering, including ties,
empty masks and unsuccessful searches. It receives two stored vectors.
-/
namespace UMP.UnitFirst
open UnitBatch
variable {r n : ℕ}

/-- The live mask is created by a single fill. Each iteration pays for
a counter test, an increment and a write, plus the final test. -/
private def fill : (r : ℕ) → Vector Bool r × ℕ
  | 0 => (#v[],1)
  | r+1 =>
    let a := fill r
    (a.1.push true,a.2+1+1+1)

private theorem fill_spec (r : ℕ) :
    (fill r).1 = Vector.replicate r true ∧ (fill r).2 = 3*r+1 := by
  induction r with
  | zero => simp [fill]
  | succ r ih =>
    simp only [fill,ih.1,ih.2]
    constructor
    · ext i h
      rw [Vector.getElem_push]
      split <;> simp
    · omega

def start (r n : ℕ) : Book r n × ℕ :=
  let a := fill r
  (⟨a.1,[]⟩,a.2+1)

theorem start_spec (r n : ℕ) :
    (start r n).1 = Book.empty r n ∧ (start r n).2 ≤ 3*r+2 := by
  simp [start, Book.empty, (fill_spec r).1,(fill_spec r).2,Nat.add_assoc]

/-- Consume the previous mask. Write two locations, then write a history
node with three scalar fields and a link, and advance its head. -/
def next (a : Book r n) (i : Fin n) (x y : Fin r) : Book r n × ℕ :=
  let live := (a.live.set x.val false).set y.val false
  (⟨live,(i,x,y)::a.history⟩,2+3+1+1)

theorem next_spec (a : Book r n) (i : Fin n) (x y : Fin r) :
    (next a i x y).1 = a.next i x y ∧ (next a i x y).2 ≤ 20 := by
  refine ⟨?_,by change 7 ≤ 20; decide⟩
  simp only [next,Book.next]
  congr 1
  ext j hj
  by_cases hx : j = x.val
  · subst j
    by_cases hxy : y.val = x.val
    · simp [Fin.ext hxy]
    · simp [hxy]
  · by_cases hy : j = y.val
    · subst j
      simp
    · simp [Ne.symm hx,Ne.symm hy,Fin.ext_iff,hx,hy]

variable {F : Type} [Field F] [DecidableEq F]

private theorem second (c d : Fin r → F) (x : Fin r) (xs : List (Fin r)) :
    (match xs.find? (fun i => decide (Root.Incident c d i ∧ i ≠ x)) with
    | none => none
    | some y =>
      if Root.Cross c d x y then some (x,y)
      else
        match xs.find? (fun i => decide (Root.Cross c d x i)) with
        | none => none
        | some z => if x ≠ z then some (x,z) else some (y,z)) =
      (xs.find? (fun i => decide (Root.Cross c d x i))).map (fun z => (x,z)) := by
  have strong (z : Fin r) (h : Root.Cross c d x z) : Root.Incident c d z ∧ z ≠ x :=
    ⟨h.flip.left,by rintro rfl; exact h rfl⟩
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : Root.Incident c d y ∧ y ≠ x
    · by_cases hit : Root.Cross c d x y
      · simp [h,hit]
      · simp only [List.find?_cons,decide_eq_true h,decide_eq_false hit,ite_eq_right hit]
        cases e : ys.find? (fun i => decide (Root.Cross c d x i)) with
        | none => rfl
        | some z =>
          have hz : Root.Cross c d x z := by simpa using List.find?_some e
          simp [Ne.symm (strong z hz).2]
    · have bad := mt (strong y) h
      simpa only [List.find?_cons,decide_eq_false h,decide_eq_false bad] using ih

private theorem two_scans (c d : Fin r → F) (xs : List (Fin r)) :
    Root.scan xs c d id =
      match xs.find? (fun z => decide (Root.Incident c d z)) with
      | none => none
      | some x =>
        (xs.find? (fun z => decide (Root.Cross c d x z))).map (fun z => (x,z)) := by
  unfold Root.scan
  cases xs.find? (fun z => decide (Root.Incident c d z)) with
  | none => rfl
  | some x =>
    dsimp only [id_eq]
    have m := second c d x xs
    cases e : xs.find? (fun i => decide (Root.Incident c d i ∧ i ≠ x)) with
    | none => rw [e] at m; exact m
    | some y =>
      rw [e] at m
      cases g : xs.find? (fun i => decide (Root.Cross c d x i)) <;> rw [g] at m <;> exact m

/-- A request is either for a first incident row or for a row forming
a nonsingular two by two minor with a fixed anchor. -/
private inductive Request (r : ℕ) where
  | first
  | cross (x : Fin r)

private def Request.criterion (c d : Fin r → F) (i : Fin r) : Request r → Bool
  | .first => decide (Root.Incident c d i)
  | .cross x => decide (Root.Cross c d x i)

/-- Read a live bit, decide the branch, then read both scalar entries
only for live rows. -/
private def load (a : Book r n) (u v : Vector F r) (i : Fin r) : (F × F) × ℕ :=
  if a.live[i.val] then ((u.get i,v.get i),1+1+2) else ((0,0),1+1)

private def probe (a : Book r n) (u v : Vector F r) (i : Fin r) : Request r → Bool × ℕ
  | .first =>
    let q := load a u v i
    (decide (q.1.1 ≠ 0 ∨ q.1.2 ≠ 0), 1+q.2+2+1)
  | .cross x =>
    let p := load a u v x
    let q := load a u v i
    (decide (p.1.1*q.1.2-q.1.1*p.1.2 ≠ 0), 1+p.2+q.2+2+1+1)

private theorem probe_spec (a : Book r n) (u v : Vector F r) (i : Fin r) (k : Request r) :
    (probe a u v i k).1 = k.criterion (masked a u.get) (masked a v.get) i ∧
    (probe a u v i k).2 ≤ 13 := by
  cases k with
  | first =>
    cases e : a.live[i.val] <;> simp [probe,load,Request.criterion,masked,Root.Incident,e]
  | cross x =>
    cases e : a.live[i.val] <;> cases h : a.live[x.val] <;>
      simp [probe,load,Request.criterion,masked,Root.Cross,e,h,sub_eq_zero]

/-- The index range is a counted loop. Check its bound and test the
answer. On a miss advance, and on success return the current index. -/
private def findRow (a : Book r n) (u v : Vector F r) (k : Request r) :
    List (Fin r) → Option (Fin r) × ℕ
  | [] => (none,1)
  | i::xs =>
    let b := probe a u v i k
    if b.1 then (some i,1+b.2+1+1)
    else
      let z := findRow a u v k xs
      (z.1,1+b.2+1+1+z.2)

private theorem findRow_spec (a : Book r n) (u v : Vector F r) (k : Request r)
    (xs : List (Fin r)) :
    (findRow a u v k xs).1 =
      xs.find? (fun i => k.criterion (masked a u.get) (masked a v.get) i) ∧
    (findRow a u v k xs).2 ≤ 16*xs.length+1 := by
  induction xs with
  | nil => simp [findRow]
  | cons i xs ih =>
    have h := probe_spec a u v i k
    rw [findRow,List.find?_cons,← h.1]
    dsimp only
    cases (probe a u v i k).1 <;> simp [ih.1] <;> omega

def seek (a : Book r n) (u v : Vector F r) : Option (Fin r × Fin r) × ℕ :=
  let w := findRow a u v .first (List.finRange r)
  match w.1 with
  | none => (none,w.2+1)
  | some x =>
    let z := findRow a u v (.cross x) (List.finRange r)
    (z.1.map (fun y => (x,y)),w.2+1+z.2+1+2)

theorem seek_spec (a : Book r n) (u v : Vector F r) :
    (seek a u v).1 = UnitBatch.seek a u.get v.get ∧ (seek a u v).2 ≤ 1000*r+100 := by
  have w := findRow_spec a u v .first (List.finRange r)
  rw [List.length_finRange] at w
  simp only [seek,UnitBatch.seek,two_scans,w.1,Request.criterion]
  cases (List.finRange r).find? (fun i =>
      decide (Root.Incident (masked a u.get) (masked a v.get) i)) with
  | none => dsimp only; exact ⟨rfl,by omega⟩
  | some x =>
    have z := findRow_spec a u v (.cross x) (List.finRange r)
    rw [List.length_finRange] at z
    simp only [z.1,Request.criterion,true_and]
    omega

end UMP.UnitFirst
