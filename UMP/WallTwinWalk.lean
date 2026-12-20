import UMP.WallTwinTransfer

/-!
# Constructing the next oriented forest

A pending pair (x,y) points back to an already visited live parent y.
Every discovered vertex receives at most one parent. The stack is drained
before the next root is started. Dead vertices are leaves and never roots.
-/
namespace UMP.Shell.TreeTransfer.Twins.Walk
open TreeBasis
variable {C : Type} [DecidableEq C]

def bucket : List (C × C) → C → List C
  | [] => fun _ => []
  | (x,y) :: l =>
    let b := bucket l
    Function.update b y (x :: b y)

theorem bucket_iff (l : List (C × C)) (x y : C) : x ∈ bucket l y ↔ (x,y) ∈ l := by
  induction l with
  | nil => simp [bucket]
  | cons p l ih =>
    obtain ⟨u,v⟩ := p
    by_cases h : y = v
    · subst v
      simp [bucket,ih]
    · simp [bucket,ih,h]

def neighbors (l : List (C × C)) := bucket (l ++ l.map Prod.swap)

theorem neighbors_iff (l : List (C × C)) (x y : C) :
    x ∈ neighbors l y ↔ tree l x y := by
  simp only [neighbors,bucket_iff,List.mem_append,List.mem_map,tree]
  apply or_congr_right
  constructor
  · rintro ⟨⟨i,j⟩,h,k⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    exact h
  · exact fun h => ⟨(y,x),h,rfl⟩

structure State (C : Type) where
  unseen : Finset C
  todo : List (C × C)
  roots : List C
  out : List (C × C)

variable (adj : C → List C) (on : C → Bool)

def links (u : C) :=
  if on u then (adj u).map (fun x => (x,u)) else []

omit [DecidableEq C] in
theorem links_iff {u x y : C} : (x,y) ∈ links adj on u ↔
    on u = true ∧ x ∈ adj u ∧ y = u := by
  cases h : on u <;> simp [links,h,eq_comm]

def visit (s : State C) (u : C) : State C :=
  {s with unseen := s.unseen.erase u, todo := links adj on u ++ s.todo}

def step (s : State C) : State C :=
  match s.todo with
  | (u,v) :: q =>
    if u ∈ s.unseen then
      visit adj on {s with todo := q, out := (u,v) :: s.out} u
    else {s with todo := q}
  | [] =>
    match s.roots with
    | [] => s
    | u :: r =>
      if u ∈ s.unseen ∧ on u then visit adj on {s with roots := r} u
      else {s with roots := r}

def budget (s : State C) :=
  s.todo.length + s.roots.length + ∑ x ∈ s.unseen, (links adj on x).length

omit [DecidableEq C] in
theorem budget_empty {s : State C} (h : budget adj on s = 0) :
    s.todo = [] ∧ s.roots = [] := by
  unfold budget at h
  simp only [Nat.add_eq_zero_iff,List.length_eq_zero_iff] at h
  exact h.1

theorem budget_visit {s : State C} {u : C} (hu : u ∈ s.unseen) :
    budget adj on (visit adj on s u) = budget adj on s := by
  unfold budget visit
  simp only [List.length_append]
  rw [← Finset.add_sum_erase s.unseen (fun i => (links adj on i).length) hu]
  omega

theorem budget_step (s : State C) (h : s.todo ≠ [] ∨ s.roots ≠ []) :
    budget adj on (step adj on s) + 1 = budget adj on s := by
  unfold step
  split
  · rename_i u v q hq
    split
    · rename_i hu
      rw [budget_visit adj on (s := {s with todo := q, out := (u,v) :: s.out}) hu]
      simp only [budget,hq,List.length_cons]
      omega
    · simp only [budget,hq,List.length_cons]
      omega
  · rename_i hq
    split
    · rename_i hr
      exact (h.elim (fun n => n hq) (fun n => n hr)).elim
    · rename_i u r hr
      split
      · rename_i hu
        rw [budget_visit adj on (s := {s with roots := r}) hu.1]
        simp only [budget,hr,List.length_cons]
        omega
      · simp only [budget,hr,List.length_cons]
        omega

def run : ℕ → State C → State C
  | 0, s => s
  | n+1, s => run n (step adj on s)

theorem done {s : State C} {n : ℕ} (h : budget adj on s ≤ n) :
    (run adj on n s).todo = [] ∧ (run adj on n s).roots = [] := by
  induction n generalizing s with
  | zero => exact budget_empty adj on (Nat.eq_zero_of_le_zero h)
  | succ n ih =>
    rw [run]
    by_cases empty : s.todo = [] ∧ s.roots = []
    · have fixed : ∀ m, run adj on m s = s := by
        intro m
        induction m with
        | zero => rfl
        | succ m prev =>
          rw [run,show step adj on s = s by simp [step,empty.1,empty.2],prev]
      rw [show step adj on s = s by simp [step,empty.1,empty.2], fixed]
      exact empty
    · have dec := budget_step adj on s (by tauto)
      exact ih (by omega)

end UMP.Shell.TreeTransfer.Twins.Walk
