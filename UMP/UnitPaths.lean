import UMP.UnitBoard

/-!
# Numbered predecessor arrays

Each layer has a direct directory built once. Taking a suffix of the
stored lists only drops pointers. The selected path reads one parent
or one ordered edge at each step.
-/
namespace UMP.UnitWall
open Shell.Chain Shell.Chain.Probe
variable {m : ℕ}

abbrev Parents (m : ℕ) := List (Position m → Position m)
abbrev Joints (m : ℕ) := List (Position m × Position m → Position m × Position m)

def parents (l : List (Links (Fin m))) : Parents m :=
  l.map fun ls =>
    let a := indexed Prod.fst ls
    fun x => ((a x).getD (x,x)).2

def joints (l : Sweep.Pages m) : Joints m :=
  l.map fun ls =>
    let a := indexed (fun e => (e.i,e.j)) ls.2
    fun u => ((a u).map (fun e => (e.x,e.y))).getD u

def trail : Parents m → Position m → List (Fin m)
  | [],_ => []
  | a::l,x => Probe.slot x ++ trail l (a x)

def trace : ℕ → Joints m → Position m → Position m → List (Fin m)
  | 0,_,x,_ => Probe.slot x
  | i+1,l,x,y =>
    let p := (l.headD id) (x,y)
    Probe.slot x ++ Probe.slot y ++ trace i l.tail p.1 p.2

theorem trail_eq (l : List (Links (Fin m))) (x : Position m) :
    trail (parents l) x = backtrack l x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    simp only [parents,List.map_cons,trail,indexed_eq,backtrack,parent] at ih ⊢
    exact congrArg _ (ih _)

theorem trace_eq (i : ℕ) (l : Sweep.Pages m) (x y : Position m) :
    trace i (joints l) x y = Sweep.follow i l x y := by
  induction i generalizing l x y with
  | zero => rfl
  | succ i ih =>
    cases l with
    | nil =>
      rw [trace,Sweep.follow]
      exact congrArg _ (ih [] x y)
    | cons e l =>
      have a : indexed (fun u => (u.i,u.j)) e.2 (x,y) =
          e.2.find? (fun u => decide (u.i = x ∧ u.j = y)) := by
        simp [indexed_eq]
      rw [trace,Sweep.follow]
      simp only [joints,List.map_cons,List.headD_cons,List.tail_cons,a]
      cases e.2.find? (fun u => decide (u.i = x ∧ u.j = y)) <;>
        exact congrArg _ (ih l _ _)

theorem trail_drop (l : List (Links (Fin m))) (i : ℕ) :
    trail ((parents l).drop i) = backtrack (l.drop i) := by
  rw [parents,← List.map_drop]; exact funext (trail_eq _)

theorem trace_drop (l : Sweep.Pages m) (i j : ℕ) :
    trace j ((joints l).drop i) = Sweep.follow j (l.drop i) := by
  rw [joints,← List.map_drop]; exact funext fun x => funext (trace_eq _ _ x)

theorem slot_size (x : Position m) : (Probe.slot x).length ≤ 1 := by
  rcases x with i|i|b <;> simp [Probe.slot]

theorem trail_length (l : Parents m) (x : Position m) : (trail l x).length ≤ l.length := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [trail,List.length_append,List.length_cons]
    exact (Nat.add_le_add (slot_size x) (ih _)).trans_eq (Nat.add_comm _ _)

theorem trace_length (i : ℕ) (l : Joints m) (x y : Position m) :
    (trace i l x y).length ≤ 2*i+1 := by
  induction i generalizing l x y with
  | zero => exact slot_size x
  | succ i ih =>
    rw [trace,List.length_append,List.length_append]
    exact (Nat.add_le_add (Nat.add_le_add (slot_size x) (slot_size y))
      (ih _ _ _)).trans_eq (by omega)

end UMP.UnitWall
