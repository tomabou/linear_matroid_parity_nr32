import UMP.UnitTriScalar
import UMP.CostCursorBuffered
import UMP.CostCursorSweep

/-! # Recursive comparisons that expand each buffered source read

A call pays exactly for copying both input columns from the current
buffer. In the failed-child loop only these private columns are read.
The common allowance is propagated through every failed descent.
-/
namespace UMP.Root.UnitStep.Stack.ScanCost
open UMP.Profile Cursor
variable {F R S T J : Type} [Field F] [DecidableEq F] [DecidableEq R] {u : ℕ}

def Tracks (u : ℕ) (child : Ask R S T) (q : Engine R S T) : Prop :=
  ∀ i j s, (child i j s).1 = q.ask i j s ∧
    (child i j s).2 ≤ (180+u)*(q.ask i j s).visits + 48

theorem tracks_source (live : R → Bool) (u : ℕ) : Tracks u (source live) (start live) := by
  intro i j s
  obtain ⟨eq,le⟩ := source_spec live i j s
  rw [Nat.add_mul]
  exact ⟨eq,by omega⟩

private theorem row_paid {p : R → Bool} {xs : List R} {c d : R → F}
    {C : R → R} {a e f : R} {g : Option R}
    (h : choose c d C a (seek p xs).rest.head? g = some (e,f)) :
    0 < (seek p xs).visits := by
  cases xs with
  | nil => simp [seek,choose] at h
  | cons i xs => cases e : p i <;> simp [seek,e]

private theorem and_iff (p q : Prop) [Decidable p] [Decidable q] :
    (decide p && decide q) = decide (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

theorem loop_buffered {child : Ask R S T} {q : Engine R S T} (ok : Tracks u child q)
    {order : List R} (all : ∀ i, i ∈ order)
    (c d : R → F) (a : R) (g : Option R) (C : R → R)
    (k : ℕ) (M : R → Bool) (ρ : R) (s : S) (rows : List R) :
    let t := loop child order c d a g C k M ρ s rows
    let v := taggedClimb q c d a g C k M ρ s rows
    t.1 = v ∧ t.2 ≤ (180+u)*v.visits + 7*order.length + 28 := by
  dsimp only
  induction k generalizing M ρ s rows with
  | zero =>
    obtain ⟨eq,le⟩ := flush_spec C M ρ order all
    simp only [loop,taggedClimb,eq,le,true_and]
    omega
  | succ k ih =>
    obtain ⟨eq,le⟩ := flush_spec C M ρ order all
    obtain ⟨pe,pl⟩ := scan_spec
      (.both (.incident c d) (.different C M ρ a))
      (beta c d a (tagged C M ρ))
      (fun i => by
        refine ⟨?_,le_rfl⟩
        simp only [Test.run,color,beta,Incident,tagged]
        apply and_iff) rows
    obtain ⟨we,wl⟩ := pick_spec c d C M ρ a
      (seek (beta c d a (tagged C M ρ)) rows).rest.head? g
    rw [loop,taggedClimb]
    dsimp only
    rw [pe,we]
    split
    · rename_i miss
      simp only [miss,eq,le,true_and,Nat.add_mul]
      omega
    · rename_i e f hit
      have hp := row_paid hit
      obtain ⟨be,bl⟩ := ok e f s
      simp only [hit,be]
      split
      · rename_i win
        simp only [win,eq,le,true_and,Nat.mul_add]
        rw [Nat.add_mul] at bl
        simp only [Nat.add_mul]
        omega
      · rename_i lose
        obtain ⟨ue,ul⟩ := ih (Function.update (Function.update M (C e) true) (C f) true)
          (tagged C M ρ e) (q.ask e f s).state (seek (beta c d a (tagged C M ρ)) rows).rest
        have ref : color C M ρ e = (tagged C M ρ e,3) := rfl
        simp only [lose,ref,ue,true_and,Nat.mul_add]
        simp only [Nat.add_mul] at bl ul ⊢
        omega

/-- Materialize the two private columns by the physical row key. Each
iteration reads a row, computes its key, writes two scalar slots and
advances. Old scratch contents are overwritten before being read. -/
def gatherPair {m : ℕ} (scratch : Vector F m × Vector F m) (key : R → Fin m) (B : Buffer R J F) (i j : J) :
    List R → (Vector F m × Vector F m) × ℕ
  | [] => (scratch,1)
  | x::xs =>
    let v := gatherPair scratch key B i j xs
    let a := Buffer.Gather.probe B i x
    let b := Buffer.Gather.probe B j x
    ((v.1.1.set (key x).val a.1, v.1.2.set (key x).val b.1),
     1+1+1+2+1+a.2+b.2+v.2)

def pairCols {m : ℕ} (scratch : Vector F m × Vector F m) (key : R → Fin m) (B : Buffer R J F) (i j : J) (xs : List R) :=
  let v := gatherPair scratch key B i j xs
  ((fun x => v.1.1[(key x).val],fun x => v.1.2[(key x).val]),v.2)

omit [DecidableEq F] [DecidableEq R] in
theorem pairCols_spec {m : ℕ} (scratch : Vector F m × Vector F m) (key : R → Fin m) (inj : Function.Injective key)
    (B : Buffer R J F) (i j : J) (xs : List R) (all : ∀ x, x ∈ xs) :
    pairCols scratch key B i j xs =
      ((B.read i,B.read j),1+(48+48*B.tail.length)*xs.length) := by
  have point (x : R) : (pairCols scratch key B i j xs).1.1 x = B.read i x ∧
      (pairCols scratch key B i j xs).1.2 x = B.read j x := by
    specialize all x
    induction xs with
    | nil => contradiction
    | cons y ys ih =>
      by_cases e : x = y
      · subst y
        simp [pairCols,gatherPair,Buffer.Gather.probe_spec]
      · have h : (key x).val ≠ (key y).val := fun he => e (inj (Fin.ext he))
        simpa [pairCols,gatherPair,h,Ne.symm h] using ih ((List.mem_cons.mp all).resolve_left e)
  refine Prod.ext (Prod.ext (funext fun x => (point x).1) (funext fun x => (point x).2)) ?_
  clear point all
  change (gatherPair scratch key B i j xs).2 = 1+(48+48*B.tail.length)*xs.length
  induction xs with
  | nil => simp [gatherPair]
  | cons x xs ih =>
    simp only [gatherPair,Buffer.Gather.probe_spec,ih,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

/-- Count the actual rows. Charge one test, advance and increment
per row. The extra test of the cursor tag in activeRows is reserved in
the same loop. -/
private def numRows : List R → ℕ × ℕ
  | [] => (0,1)
  | _::xs =>
    let z := numRows xs
    (z.1+1,1+1+1+1+z.2)

omit [DecidableEq R] in
private theorem numRows_spec (xs : List R) : numRows xs = (xs.length,1+4*xs.length) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [numRows,ih]; omega

/-- The columns, masks and order are references supplied by the current
snapshot. Count rows for the recursion limit. Fetch both column references,
filter once, and start alpha. If alpha hits, scan gamma, fetch the original
class name, clear scratch, increment the row count and enter beta. -/
def fromBuffer {m : ℕ} (scratch : Vector F m × Vector F m) (key : R → Fin m) (child : Ask R S T) (live : R → Bool) (order : List R) (B : Buffer R J F) :
    Ask J (Registry R S) (Path R T) := fun i j s =>
  let rows := numRows order
  let cols := pairCols scratch key B i j order
  let c := cols.1.1
  let d := cols.1.2
  let xs := activeRows live order
  let u := scan (.incident c d) xs.1
  let n := rows.2+2+cols.2+xs.2+u.2+1
  match u.1.rest.head? with
  | none => (⟨s,none,rows.1+u.1.visits⟩,n)
  | some a =>
    let g := scan (.cross c d a) xs.1
    let ρ := s.1 a
    let M := clear (fun _ => false) ρ order
    let z := loop child order c d a g.1.rest.head? s.1 (rows.1+1) M.1 ρ s.2 xs.1
    (⟨z.1.state,z.1.out,rows.1+u.1.visits+g.1.visits+z.1.visits⟩,
      n+1+g.2+2+1+M.2+1+1+z.2)

variable [Fintype R]

theorem fromBuffer_spec {m : ℕ} (scratch : Vector F m × Vector F m) (key : R → Fin m) (inj : Function.Injective key)
    {child : Ask R S T} {q : Engine R S T} (ok : Tracks u child q)
    {order : List R} (all : ∀ i, i ∈ order) (size : order.length = Fintype.card R) (B : Buffer R J F) :
    (48+48*B.tail.length ≤ u) → Tracks u (fromBuffer scratch key child q.active order B) (q.step order B.read) := by
  intro fee
  let A := B.read
  intro i j s
  obtain ⟨xe,xl⟩ := activeRows_spec q.active order
  obtain ⟨ue,ul⟩ := scan_spec (.incident (A i) (A j))
    (fun r => decide (Incident (A i) (A j) r)) (fun _ => by simp [Test.run,Incident])
    (order.filter q.active)
  have mul : (48+48*B.tail.length)*order.length ≤ u*order.length := by
    exact Nat.mul_le_mul_right _ fee
  change (fromBuffer scratch key child q.active order B i j s).1 = (q.step order A).ask i j s ∧
    (fromBuffer scratch key child q.active order B i j s).2 ≤ (180+u)*((q.step order A).ask i j s).visits+48
  have col : pairCols scratch key B i j order =
      ((A i,A j),1+(48+48*B.tail.length)*order.length) :=
    pairCols_spec scratch key inj _ _ _ _ all
  rw [Nat.add_mul] at mul
  simp only [fromBuffer,numRows_spec,Engine.step,Stack.compare,col,xe,ue]
  split
  · rename_i miss
    simp only [miss,true_and,Nat.mul_add,Nat.add_mul]
    omega
  · rename_i a h
    obtain ⟨ge,gl⟩ := scan_spec (.cross (A i) (A j) a)
      (fun r => decide (Cross (A i) (A j) a r))
      (fun _ => by simp [Test.run,Cross,sub_eq_zero]) (order.filter q.active)
    obtain ⟨me,ml⟩ := clear_spec (fun _ => false) (s.1 a) order all
    obtain ⟨ze,zl⟩ := loop_buffered ok all (A i) (A j) a
      (seek (fun r => decide (Cross (A i) (A j) a r)) (order.filter q.active)).rest.head?
      s.1 (Fintype.card R+1) (fun i => decide (i = s.1 a)) (s.1 a) s.2 (order.filter q.active)
    rw [tagged_start] at ze zl
    simp only [size] at mul xl ml ⊢

    simp only [h,ge,me,ml,ze,true_and,Nat.mul_add,Nat.add_mul]
    rw [Nat.add_mul] at zl
    omega

omit [Fintype R] in
section
omit [DecidableEq R] in
private theorem tailFresh {qs : List (R × R)} {C : R → R} {i j : R}
    (h : Fresh ((i,j)::qs) C) : Fresh qs C :=
  fun p hp => h p (List.mem_cons_of_mem _ hp)

private theorem storeFresh {qs : List (R × R)} {C : R → R} {i j : R}
    (h : Fresh ((i,j)::qs) C) (pd : Private ((i,j)::qs)) :
    Fresh qs (Function.update C j (C i)) := by
  intro p hp z
  obtain ⟨hi,hj⟩ := (List.pairwise_cons.mp pd).1 p hp
  have eq := tailFresh h p hp
  by_cases e : z = j
  · simp [e,eq,hi,hj]
  · rw [Function.update_of_ne e,eq]

private theorem singletonStore {C : R → R} {i j : R}
    (h : ∀ z, C z = j ↔ z = j) :
    Function.update C j (C i) = combine C i j := by
  have hj := (h j).mpr rfl
  funext z
  simp [Function.update_apply,combine,hj,h]

theorem openBuffered_spec {q : Engine R S T} {ask : Ask R S T} (ok : Tracks u ask q)
    {qs : List (R × R)} {i j : R} {s : Registry R S}
    (pd : Private ((i,j)::qs)) (h : Fresh ((i,j)::qs) s.1) :
    let b := openOne q.active ask i j s
    b.1 = openPair q i j s ∧ b.2 ≤ (180+u)*b.1.visits + 60 ∧ Fresh qs b.1.state.1 := by
  obtain ⟨eq,le⟩ := ok i j s.2
  simp only [openOne,openPair,eq]
  split
  · cases e : (q.ask i j s.2).out
    · exact ⟨by dsimp only; rw [singletonStore (h (i,j) List.mem_cons_self)],by dsimp; omega,storeFresh h pd⟩
    · exact ⟨rfl,by dsimp; omega,tailFresh h⟩
  · exact ⟨rfl,by dsimp; omega,tailFresh h⟩

end
end UMP.Root.UnitStep.Stack.ScanCost
