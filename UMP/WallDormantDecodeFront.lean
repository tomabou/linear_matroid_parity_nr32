import UMP.WallFrontTape
import UMP.WallHighPath

/-! # One physical predecessor array for the entire lower sweep

Different levels have disjoint keys. The sweep's history can therefore
be indexed by the position alone, including both anchors. Reconstructing
a lower prefix then uses at most one array read per level. The equality
also covers off-path queries, where the original lookup defaults to self.
-/

namespace UMP.Shell.Chain.Probe.Trace
open Sum
variable {m p : ℕ} {F : Type} [Field F] [DecidableEq F]

abbrev Point (m : ℕ) := V (Fin m) Bool

def code : Point m → ℕ
  | inl i => 2+i.val
  | inr (inl i) => 2+m+i.val
  | inr (inr false) => 0
  | inr (inr true) => 1

theorem code_lt (x : Point m) : code x < 2*m+2 := by
  rcases x with i|i|(_|_) <;> simp only [code] <;> omega

theorem code_injective : Function.Injective (code (m := m)) := by
  rintro (i|i|(_|_)) (j|j|(_|_)) <;> simp [code] <;> omega

abbrev Cells (m : ℕ) := Array (Option (Point m))

def index (xs : Links (Fin m)) : Cells m :=
  xs.foldr (fun e a => a.setIfInBounds (code e.1) (some e.2))
    (Array.replicate (2*m+2) none)

theorem index_size (xs : Links (Fin m)) : (index xs).size = 2*m+2 := by
  induction xs with
  | nil => simp [index]
  | cons e l ih =>
    change ((index l).setIfInBounds _ _).size = _
    rw [Array.size_setIfInBounds,ih]

def read (a : Cells m) (x : Point m) := a[code x]?.join.getD x

theorem index_read (xs : Links (Fin m)) (x : Point m) :
    read (index xs) x = parent xs x := by
  induction xs with
  | nil => simp [read,index,parent,code_lt]
  | cons e l ih =>
    obtain ⟨y,z⟩ := e
    change read ((index l).setIfInBounds (code y) (some z)) x = _
    by_cases eq : y = x
    · subst y
      simp [read,parent,index_size,code_lt]
    have ne : code y ≠ code x := fun q => eq (code_injective q)
    simp [read,parent,ne,eq] at ih ⊢
    exact ih

variable {a : Point m → ℕ} {ls : List (Links (Fin m))}

def Ranked (a : Point m → ℕ) (p : ℕ) : List (Links (Fin m)) → Prop
  | [] => True
  | l::t => (∀ e ∈ l, a e.1 = p+t.length) ∧ Ranked a p t

theorem forward_layers (M : Matrix (Point m) (Point m) F)
    (base : a (anchor _) = p) (n : ℕ) :
    let l := (forward M a (indexed a) p n).history
    Ranked a p l ∧ l.length = n+1 := by
  induction n with
  | zero =>
    simp only [Tape.history,forward,Ranked,List.length_nil,Nat.add_zero,List.length_cons]
    exact ⟨⟨by simpa using base,trivial⟩,trivial⟩
  | succ n ih =>
    obtain ⟨valid,len⟩ := ih
    let t := forward M a (indexed a) p n
    have sz : t.history.length = n+1 := len
    let next := (forward M a (indexed a) p (n+1)).now
    change Ranked a p (next :: t.history) ∧ (next :: t.history).length = _
    rw [Ranked,List.length_cons,sz]
    refine ⟨⟨?_,valid⟩,rfl⟩
    rintro ⟨x,y⟩ w
    unfold next at w
    rw [forward] at w
    have grade := (indexed_mem a _ _).mp (links_spec w).1
    exact grade.trans (Nat.add_assoc _ _ _)

theorem Ranked.absent (ok : Ranked a p ls) {x : Point m} (high : p+ls.length ≤ a x) :
    ls.flatten.find? (fun e => decide (e.1 = x)) = none := by
  induction ls with
  | nil => rfl
  | cons l t ih =>
    obtain ⟨now,tail⟩ := ok
    rw [List.flatten_cons,List.find?_append]
    rw [show l.find? (fun e => decide (e.1 = x)) = none by
      apply List.find?_eq_none.mpr
      intro u mu e
      have key := now u mu
      rw [show u.1 = x from of_decide_eq_true e] at key
      rw [List.length_cons] at high
      omega]
    exact ih tail (by simp only [List.length_cons] at high; omega)

def trace (a : Point m → ℕ) (p : ℕ) (cells : Cells m) : ℕ → Point m → List (Fin m)
  | 0,_ => []
  | n+1,x =>
    slot x ++ trace a p cells n (if a x = p+n then read cells x else x)

theorem trace_eq (ok : Ranked a p ls) (cells : Cells m)
    (same : ∀ x, a x < p+ls.length → read cells x = parent ls.flatten x)
    (drop : ℕ) (x : Point m) :
    trace a p cells (ls.length-drop) x = backtrack (ls.drop drop) x := by
  induction ls generalizing drop x with
  | nil => simp [trace,backtrack]
  | cons l t ih =>
    obtain ⟨now,tail⟩ := ok
    have sub (x : Point m) (low : a x < p+t.length) :
        read cells x = parent t.flatten x := by
      rw [same x (by simp only [List.length_cons]; omega),parent,List.flatten_cons,List.find?_append]
      have none : l.find? (fun e => decide (e.1 = x)) = none := by
        apply List.find?_eq_none.mpr
        intro u mu e
        have key := now u mu
        rw [show u.1 = x from of_decide_eq_true e] at key
        omega
      rw [none]
      rfl
    cases drop with
    | succ d =>
      rw [List.drop_succ_cons,List.length_cons,Nat.succ_sub_succ_eq_sub]
      exact ih tail sub d x
    | zero =>
      rw [List.drop_zero,Nat.sub_zero,List.length_cons,trace,backtrack]
      have step : (if a x = p+t.length then read cells x else x) = parent l x := by
        split
        · rename_i grade
          rw [same x (by simp only [List.length_cons]; omega),parent,List.flatten_cons,
            List.find?_append,tail.absent (le_of_eq grade.symm)]
          simp [parent]
        · rename_i off
          have none : l.find? (fun e => decide (e.1 = x)) = none := by
            apply List.find?_eq_none.mpr
            intro u mu e
            exact off ((congrArg a (show u.1 = x from of_decide_eq_true e)).symm.trans (now u mu))
          rw [parent,none]
          rfl
      rw [step]
      exact congrArg (slot x ++ ·) (ih tail sub 0 (parent l x))

theorem sweep (M : Matrix (Point m) (Point m) F)
    (base : a (anchor _) = p) (n d : ℕ) (x : Point m) :
    let l := (forward M a (indexed a) p n).history
    trace a p (index l.flatten) (n+1-d) x = backtrack (l.drop d) x := by
  obtain ⟨ok,len⟩ := forward_layers M base n
  rw [← len]
  exact trace_eq ok _ (fun u _ => index_read _ u) d x

private theorem interval (xs : List (Point m)) (a : Point m → ℕ) (b : ℕ) :
    (xs.filter fun x => a x == b+1).length +
      (xs.filter fun x => decide (a x ≤ b)).length =
    (xs.filter fun x => decide (a x ≤ b+1)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : a x ≤ b
    · have h' : a x ≤ b+1 := by omega
      have ne : a x ≠ b+1 := by omega
      simp [h,h',ne,← Nat.add_assoc,ih]
    by_cases e : a x = b+1
    · simp [e]
      omega
    have gt : ¬a x ≤ b+1 := by omega
    simp [h,e,gt,ih]

theorem visits (M : Matrix (Point m) (Point m) F)
    (base : a (anchor _) = p) (n : ℕ) :
    (forward M a (indexed a) p n).history.flatten.length ≤ 2*m+2 := by
  have bound (j : ℕ) :
      (forward M a (indexed a) p j).history.flatten.length ≤
        ((positions m).filter fun x => decide (a x ≤ p+j)).length := by
    induction j with
    | zero =>
      have mem : anchor (Fin m) ∈
          ((positions m).filter fun x => decide (a x ≤ p+0)) := by simp [positions,base]
      exact List.length_pos_of_mem mem
    | succ j ih =>
      let L := (forward M a (indexed a) p (j+1)).now
      have step : L.length ≤ (indexed a (p+j+1)).length := by
        unfold L
        rw [forward]
        exact List.length_filterMap_le _ _
      change (L :: (forward M a (indexed a) p j).history).flatten.length ≤ _
      rw [List.flatten_cons,List.length_append,← Nat.add_assoc,← interval]
      exact Nat.add_le_add step ih
  refine (bound n).trans ((List.length_filter_le _ _).trans_eq ?_)
  simp [positions]
  omega

def upper (M : Matrix (Point m) (Point m) F) (a : Point m → ℕ) (h p f : ℕ) :=
  let b := 2*h+1-f
  let n := b-p
  let slots := index (forward M a (indexed a) p n).history.flatten
  let tail := (backward M a (indexed a) h (h-b)).history
  fun u x y => trace a p slots (n+1) u ++ traceRear tail (x,y)

theorem upper_eq (M : Matrix (Point m) (Point m) F)
    (base : a (anchor _) = p) (h f : ℕ) :
    upper M a h p f = joinPath M a h p f := by
  funext u x y
  unfold upper joinPath
  exact congrArg (· ++ suffix M a h (h-(2*h+1-f)) x y)
    (sweep M base (2*h+1-f-p) 0 u)

end UMP.Shell.Chain.Probe.Trace
