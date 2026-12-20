import UMP.CostCursor

/-!
# A recursive comparator with a depth-independent conversion factor

Child comparisons are paid on both success and failure. A call to a child
requires a nonempty beta scan. Hence even an empty child level's constant
overhead has a concrete parent visit to pay for it.
-/

namespace UMP.Root.UnitStep.Stack.ScanCost
open UMP.Profile Cursor

variable {F R S T J : Type} [Field F] [DecidableEq F] [DecidableEq R]

abbrev Ask (R S T : Type) := R → R → S → Answer S T × ℕ

def Correct (run : Ask R S T) (q : Engine R S T) : Prop :=
  ∀ i j s, (run i j s).1 = q.ask i j s ∧ (run i j s).2 ≤ 180*(q.ask i j s).visits + 48

/-- Two live reads, one index comparison, two Boolean operations and
a conditional. -/
def source (live : R → Bool) : Ask R Unit Unit := fun i j _ =>
  (⟨(),if live i = true ∧ live j = true ∧ i ≠ j then some () else none,1⟩,
   2+1+2+1)

theorem source_spec (live : R → Bool) : Correct (source live) (start live) := by
  intro i j s
  simp [source,start,initial]

/-- A final class pass on all exits, even if the last scan was empty.
Each nonempty iteration tests fuel, scans beta and branches on the choice.
The success branch reads two IDs, descends, tests the answer and saves
two IDs plus the tail reference. The failure branch instead reads and marks
two original colors, saves the new representative and decrements fuel. -/
def loop (child : Ask R S T) (order : List R) (c d : R → F)
    (a : R) (g : Option R) (C : R → R) :
    ℕ → (R → Bool) → R → S → List R → Answer (Registry R S) (Path R T) × ℕ
  | 0, M, ρ, s, _ =>
    let t := flush C M ρ order
    (⟨(t.1,s),none,0⟩, 1+t.2)
  | k+1, M, ρ, s, rows =>
    let p := scan (.both (.incident c d) (.different C M ρ a)) rows
    let w := pick c d C M ρ a p.1.rest.head? g
    let n := 1+p.2+w.2+1
    match w.1 with
    | none =>
      let t := flush C M ρ order
      (⟨(t.1,s),none,p.1.visits⟩, n+t.2)
    | some (e,f) =>
      let b := child e f s
      let m := n+2+1+b.2+1
      match b.1.out with
      | some t =>
        let z := flush C M ρ order
        (⟨(z.1,b.1.state),some ((e,f),t),p.1.visits+b.1.visits⟩, m+3+z.2)
      | none =>
        let M' := Function.update (Function.update M (C e) true) (C f) true
        let r := color C M ρ e
        let u := loop child order c d a g C k M' r.1 b.1.state p.1.rest
        (⟨u.1.state,u.1.out,p.1.visits+b.1.visits+u.1.visits⟩, m+2+2+r.2+1+u.2)

private theorem paid {p : R → Bool} {xs : List R} {c d : R → F}
    {C : R → R} {a e f : R} {g : Option R}
    (h : choose c d C a (seek p xs).rest.head? g = some (e,f)) :
    0 < (seek p xs).visits := by
  cases xs with
  | nil => simp [seek,choose] at h
  | cons i xs => cases e : p i <;> simp [seek,e]

private theorem and_eq (p q : Prop) [Decidable p] [Decidable q] :
    (decide p && decide q) = decide (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

theorem loop_spec {child : Ask R S T} {q : Engine R S T} (ok : Correct child q)
    {order : List R} (all : ∀ i, i ∈ order)
    (c d : R → F) (a : R) (g : Option R) (C : R → R)
    (k : ℕ) (M : R → Bool) (ρ : R) (s : S) (rows : List R) :
    let t := loop child order c d a g C k M ρ s rows
    let v := taggedClimb q c d a g C k M ρ s rows
    t.1 = v ∧ t.2 ≤ 180*v.visits + 7*order.length + 28 := by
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
        apply and_eq) rows
    obtain ⟨we,wl⟩ := pick_spec c d C M ρ a
      (seek (beta c d a (tagged C M ρ)) rows).rest.head? g
    rw [loop,taggedClimb]
    dsimp only
    rw [pe,we]
    split
    · rename_i miss
      simp only [miss,eq,le,true_and]
      omega
    · rename_i e f hit
      have hp := paid hit
      obtain ⟨be,bl⟩ := ok e f s
      simp only [hit,be]
      split
      · rename_i win
        simp only [win,eq,le,true_and]
        omega
      · rename_i lose
        obtain ⟨ue,ul⟩ := ih (Function.update (Function.update M (C e) true) (C f) true)
          (tagged C M ρ e) (q.ask e f s).state (seek (beta c d a (tagged C M ρ)) rows).rest
        have ref : color C M ρ e = (tagged C M ρ e,3) := rfl
        simp only [lose,ref,ue,true_and]
        omega

/-- A call takes a private two-column snapshot. The source may be a
buffered panel. Its only reads for this call are the two per row below.
Later beta retries and repeated tests use the two scratch arrays.
Control work counts a test, one row ID, two stores and an advance.
The last component counts source reads, separately from control. -/
def columns (c d : R → F) :
    List R → ((R → F) × (R → F)) × ℕ × ℕ
  | [] => ((fun _ => 0,fun _ => 0),1,0)
  | i::xs =>
    let t := columns c d xs
    ((Function.update t.1.1 i (c i),Function.update t.1.2 i (d i)),
      1+1+2+1+t.2.1,2+t.2.2)

omit [DecidableEq F] in
theorem columns_spec (c d : R → F) (xs : List R) (all : ∀ i, i ∈ xs) :
    columns c d xs = ((c,d),5*xs.length+1,2*xs.length) := by
  have point (i : R) : (columns c d xs).1.1 i = c i ∧ (columns c d xs).1.2 i = d i := by
    specialize all i
    induction xs with
    | nil => contradiction
    | cons j xs ih =>
      by_cases e : i = j
      · simp [columns,e]
      · simp [columns,e,ih ((List.mem_cons.mp all).resolve_left e)]
  refine Prod.ext (Prod.ext (funext fun i => (point i).1) (funext fun i => (point i).2)) ?_
  clear all point
  change (columns c d xs).2 = (5*xs.length+1,2*xs.length)
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [columns,ih]; omega

variable [Fintype R]

/-- The columns, masks and order are references supplied by the current
snapshot. The row count is an array dimension. Fetch both column references,
filter once, and start alpha. If alpha hits, scan gamma, fetch the original
class name, clear scratch, increment the row count and enter beta. -/
def step (child : Ask R S T) (live : R → Bool) (order : List R) (A : J → R → F) :
    Ask J (Registry R S) (Path R T) := fun i j s =>
  let cols := columns (A i) (A j) order
  let c := cols.1.1
  let d := cols.1.2
  let xs := activeRows live order
  let u := scan (.incident c d) xs.1
  let n := 2+cols.2.1+cols.2.2+xs.2+u.2+1
  match u.1.rest.head? with
  | none => (⟨s,none,order.length+u.1.visits⟩,n)
  | some a =>
    let g := scan (.cross c d a) xs.1
    let ρ := s.1 a
    let M := clear (fun _ => false) ρ order
    let z := loop child order c d a g.1.rest.head? s.1 (Fintype.card R+1) M.1 ρ s.2 xs.1
    (⟨z.1.state,z.1.out,order.length+u.1.visits+g.1.visits+z.1.visits⟩,
      n+1+g.2+2+1+M.2+1+1+z.2)

theorem step_spec {child : Ask R S T} {q : Engine R S T} (ok : Correct child q)
    {order : List R} (all : ∀ i, i ∈ order) (A : J → R → F) :
    Correct (step child q.active order A) (q.step order A) := by
  intro i j s
  obtain ⟨xe,xl⟩ := activeRows_spec q.active order
  obtain ⟨ue,ul⟩ := scan_spec (.incident (A i) (A j))
    (fun r => decide (Incident (A i) (A j) r)) (fun _ => by simp [Test.run,Incident])
    (order.filter q.active)
  simp only [step,Engine.step,Stack.compare,columns_spec (A i) (A j) order all,xe,ue]
  split
  · rename_i miss
    simp only [miss,true_and]
    omega
  · rename_i a h
    obtain ⟨ge,gl⟩ := scan_spec (.cross (A i) (A j) a)
      (fun r => decide (Cross (A i) (A j) a r))
      (fun _ => by simp [Test.run,Cross,sub_eq_zero]) (order.filter q.active)
    obtain ⟨me,ml⟩ := clear_spec (fun _ => false) (s.1 a) order all
    obtain ⟨ze,zl⟩ := loop_spec ok all (A i) (A j) a
      (seek (fun r => decide (Cross (A i) (A j) a r)) (order.filter q.active)).rest.head?
      s.1 (Fintype.card R+1) (fun i => decide (i = s.1 a)) (s.1 a) s.2 (order.filter q.active)
    rw [tagged_start] at ze zl
    simp only [h,ge,me,ml,ze,true_and]
    omega

end UMP.Root.UnitStep.Stack.ScanCost
