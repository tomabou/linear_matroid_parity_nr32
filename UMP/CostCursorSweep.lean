import UMP.CostCursorStack
import UMP.RootVisitsRun

/-!
# Summing elementary comparator work on the physical sweep

This is a component count. It measures the full recursive comparison,
the outer loop and the update of the outer classes. It accepts materialized
panels and active bits on entry and after each successful commit. Numerical
commits, maintenance of the active bits, order construction and creation of
the initial class arrays are separate components.
-/

namespace UMP.Root.UnitStep.Stack.ScanCost

variable {F R S T M U : Type} [DecidableEq R]

/-- Every second endpoint is private to its pair among the pairs up to it. -/
def Private (qs : List (R × R)) : Prop :=
  qs.Pairwise fun p q => p.1 ≠ q.2 ∧ p.2 ≠ q.2

def Fresh (qs : List (R × R)) (C : R → R) : Prop :=
  ∀ p ∈ qs, ∀ z, C z = p.2 ↔ z = p.2

omit [DecidableEq R] in
private theorem fresh_tail {qs : List (R × R)} {C : R → R} {i j : R}
    (h : Fresh ((i,j)::qs) C) : Fresh qs C :=
  fun p hp => h p (List.mem_cons_of_mem _ hp)

private theorem fresh_write {qs : List (R × R)} {C : R → R} {i j : R}
    (h : Fresh ((i,j)::qs) C) (pd : Private ((i,j)::qs)) :
    Fresh qs (Function.update C j (C i)) := by
  intro p hp z
  obtain ⟨hi,hj⟩ := (List.pairwise_cons.mp pd).1 p hp
  have eq := fresh_tail h p hp
  by_cases e : z = j
  · simp [e,eq,hi,hj]
  · rw [Function.update_of_ne e,eq]

private theorem singleton_write {C : R → R} {i j : R}
    (h : ∀ z, C z = j ↔ z = j) :
    Function.update C j (C i) = combine C i j := by
  have hj := (h j).mpr rfl
  funext z
  simp [Function.update_apply,combine,hj,h]

/-- The central test reads two live bits and two scalar classes. On
failure one slot suffices for a merge. -/
def openOne (live : R → Bool) (ask : Ask R S T) (i j : R)
    (s : Registry R S) : Answer (Registry R S) T × ℕ :=
  let n := 2+2+1+2+1
  if live i = true ∧ live j = true ∧ s.1 i ≠ s.1 j then
    let b := ask i j s.2
    match b.1.out with
    | none => (⟨(Function.update s.1 j (s.1 i),b.1.state),none,b.1.visits⟩,n+1+b.2+1+1+1)
    | some t => (⟨(s.1,b.1.state),some t,b.1.visits⟩,n+1+b.2+1)
  else (⟨s,none,0⟩,n)

theorem openOne_spec {q : Engine R S T} {ask : Ask R S T} (ok : Correct ask q)
    {qs : List (R × R)} {i j : R} {s : Registry R S}
    (pd : Private ((i,j)::qs)) (h : Fresh ((i,j)::qs) s.1) :
    let b := openOne q.active ask i j s
    b.1 = openPair q i j s ∧ b.2 ≤ 180*b.1.visits + 60 ∧ Fresh qs b.1.state.1 := by
  obtain ⟨eq,le⟩ := ok i j s.2
  simp only [openOne,openPair,eq]
  split
  · cases e : (q.ask i j s.2).out
    · exact ⟨by dsimp only; rw [singleton_write (h (i,j) List.mem_cons_self)],by dsimp; omega,fresh_write h pd⟩
    · exact ⟨rfl,by dsimp; omega,fresh_tail h⟩
  · exact ⟨rfl,by dsimp; omega,fresh_tail h⟩

/-- One loop test, two endpoint reads, branch and advance per pair.
A success additionally saves two IDs and a path reference. -/
def walk (d : Device R S T M) (ask : M → Ask R S T) :
    List (R × R) → M → Registry R S → Run R S T M × ℕ
  | [], m, s => (⟨m,s,[],0⟩,1)
  | (i,j)::qs, m, s =>
    let b := openOne (d.snap m).active (ask m) i j s
    let n := 1+2+b.2+1+1
    match b.1.out with
    | none =>
      let u := walk d ask qs m b.1.state
      ({u.1 with visits := b.1.visits + u.1.visits}, n+u.2)
    | some t =>
      let u := walk d ask qs (d.commit m i j t) b.1.state
      ({u.1 with pivots := ((i,j),t)::u.1.pivots, visits := b.1.visits + u.1.visits},
        n+3+u.2)

theorem walk_spec {d : Device R S T M} {ask : M → Ask R S T}
    (ok : ∀ m, Correct (ask m) (d.snap m))
    {qs : List (R × R)} {m : M} {s : Registry R S}
    (pd : Private qs) (h : Fresh qs s.1) :
    let t := walk d ask qs m s
    let z := sweep d qs m (d.snap m) s
    t.1 = z ∧ t.2 ≤ 180*z.visits + 68*qs.length + 1 := by
  dsimp only
  induction qs generalizing m s with
  | nil => simp [walk,sweep]
  | cons p qs ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨e,le,fr⟩ := openOne_spec (ok m) pd h
    rw [e] at le fr
    rw [walk,sweep]
    dsimp only
    rw [e]
    split
    · rename_i miss
      obtain ⟨eq,bound⟩ := ih (m := m) (s := (openPair (d.snap m) i j s).state) (List.pairwise_cons.mp pd).2 fr
      simp only [miss,eq,List.length_cons,true_and]
      omega
    · rename_i t hit
      obtain ⟨eq,bound⟩ := ih (m := d.commit m i j t)
        (s := (openPair (d.snap m) i j s).state) (List.pairwise_cons.mp pd).2 fr
      simp only [hit,eq,List.length_cons,true_and]
      omega

end UMP.Root.UnitStep.Stack.ScanCost
