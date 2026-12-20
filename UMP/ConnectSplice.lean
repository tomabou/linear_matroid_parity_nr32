import UMP.ConnectCount

/-!
# Local edits of the path replacing a star

A splice is specified by the two stored list neighbors, either of which
may be absent. No list traversal is required to generate the edit batch.
The accounting is for the multiset of path records, even when a label
or a directed adjacency occurs more than once.
-/

namespace UMP.Connect
variable {V : Type}

def path : List V → List (Edge V)
  | [] => []
  | [_] => []
  | x :: y :: t => (x,y) :: path (y::t)

def border : Option V → Option V → List (Edge V)
  | some x,some y => [(x,y)]
  | _,_ => []

theorem path_append (p q : List V) :
    path (p ++ q) = path p ++ border p.getLast? q.head? ++ path q := by
  induction p with
  | nil => simp [path,border]
  | cons x p ih =>
    cases p with
    | nil => cases q <;> simp [path,border]
    | cons y p =>
      rw [List.cons_append] at ih
      simp only [List.cons_append,path,List.getLast?_cons_cons,ih]

theorem through (p q : List V) (x : V) :
    path (p ++ x::q) = path p ++
      (border p.getLast? (some x) ++ border (some x) q.head?) ++ path q := by
  rw [path_append]
  have h : path (x::q) = border (some x) q.head? ++ path q := by
    cases q <;> rfl
  simp only [h,List.head?_cons,List.append_assoc]

def splice (l r : Option V) (x : V) : Edit V :=
  ⟨border l r,border l (some x) ++ border (some x) r⟩

def unsplice (l r : Option V) (x : V) : Edit V :=
  ⟨border l (some x) ++ border (some x) r,border l r⟩

theorem splice_size (l r : Option V) (x : V) : (splice l r x).size ≤ 3 := by
  cases l <;> cases r <;> simp [splice,border,Edit.size]

theorem unsplice_size (l r : Option V) (x : V) : (unsplice l r x).size ≤ 3 := by
  cases l <;> cases r <;> simp [unsplice,border,Edit.size]

theorem quiet_head {B : Type} {f : V → B} {x : V} {t : List V}
    (h : Quiet (path (x::t)) f) : ∀ y ∈ x::t, f y = f x := by
  induction t generalizing x with
  | nil =>
    intro y hy
    rw [List.mem_singleton.mp hy]
  | cons a t ih =>
    rw [path,quiet_cons] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · rfl
    · exact (ih h.2 y hy).trans h.1.symm

theorem path_mem {e : Edge V} {l : List V} (h : e ∈ path l) : e.1 ∈ l ∧ e.2 ∈ l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => contradiction
    | cons y xs =>
      rw [path] at h
      rcases List.mem_cons.mp h with rfl|he
      · simp
      · exact ⟨List.mem_cons_of_mem _ (ih he).1,List.mem_cons_of_mem _ (ih he).2⟩

variable [DecidableEq V]

def Index.addAll (s : Index V) : List (Edge V) → Index V
  | [] => s
  | e::L =>
    let t := s.addAll L
    t.set e (t.count e + 1)

def Index.dropAll (s : Index V) : List (Edge V) → Index V
  | [] => s
  | e::L =>
    let t := s.dropAll L
    t.set e (t.count e - 1)

def Edit.apply (p : Edit V) (s : Index V) := (s.dropAll p.lose).addAll p.gain

variable {s : Index V}

theorem Correct.addAll (h : Correct s) (L : List (Edge V)) : Correct (s.addAll L) := by
  induction L with
  | nil => exact h
  | cons e _ ih => exact ih.set e _

theorem Correct.dropAll (h : Correct s) (L : List (Edge V)) : Correct (s.dropAll L) := by
  induction L with
  | nil => exact h
  | cons e _ ih => exact ih.set e _

theorem Correct.apply (h : Correct s) (p : Edit V) : Correct (p.apply s) :=
  (h.dropAll p.lose).addAll _

theorem Index.addAll_count (s : Index V) (L : List (Edge V)) (e : Edge V) :
    (s.addAll L).count e = s.count e + L.count e := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    dsimp only [Index.addAll]
    simp only [Index.set_count,List.count_cons,beq_iff_eq]
    split_ifs <;> grind

theorem Index.dropAll_count (s : Index V) (L : List (Edge V)) (e : Edge V) :
    (s.dropAll L).count e = s.count e - L.count e := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    dsimp only [Index.dropAll]
    simp only [Index.set_count,List.count_cons,beq_iff_eq]
    split_ifs <;> grind

theorem Edit.apply_count (p : Edit V) (s : Index V) (e : Edge V) :
    (p.apply s).count e = s.count e - p.lose.count e + p.gain.count e := by
  rw [Edit.apply,Index.addAll_count,Index.dropAll_count]

end UMP.Connect
