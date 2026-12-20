import UMP.UnitQueueAppend

/-! # An exact indexed realization of the unlimited logical level tape -/
namespace UMP.UnitSearch.Queues
variable {V X : Type}


variable (b : Levels V)

def tape : Tape V :=
  ⟨fun i => (row b i).used,fun i => (row b i).peek⟩

theorem tape_read (i j : ℕ) :
    (tape b).read i j = (row b i).peek j := by
  rw [Tape.read]
  split
  · rfl
  · next ge => exact ((row b i).beyond (le_of_not_gt ge)).symm

theorem tape_empty : tape (Buffer.empty (Buffer V)) = Tape.empty V := by
  rw [tape,row_empty]
  have h : (Buffer.empty V).peek = fun _ => none := funext Buffer.peek_empty
  simp only [h]; rfl

theorem tape_append (i : ℕ) (x : V) :
    tape (append b i x).1 = (tape b).append i x := by
  simp only [Tape.append,tape,append_eq]
  congr 1
  · funext j
    by_cases e : j = i <;> simp [e,Buffer.pushed]
  · funext j k
    by_cases e : j = i
    · subst j
      simp only [ite_true,Function.update_self,Buffer.peek_push,Function.update_apply]
    simp [e]

def emit (f : V → ℕ) : List V → Levels V → Levels V × ℕ
  | [],q => (q,2)
  | x::l,q =>
    let s := append q (f x) x
    let t := emit f l s.1
    (t.1,s.2+6+t.2)

theorem emit_eq (f : V → ℕ) (l : List V) :
    tape (emit f l b).1 = Tape.emit f l (tape b) := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih => rw [emit,Tape.emit,ih,tape_append]

theorem emit_le (f : V → ℕ) (l : List V) {k : ℕ} (lim : ∀ x ∈ l, f x ≤ k) :
    (emit f l b).2+credit (emit f l b).1 ≤ 2+(96+36*k)*l.length+credit b := by
  induction l generalizing b with
  | nil => exact le_rfl
  | cons x l ih =>
    have le := lim x List.mem_cons_self
    have t := append_le b (f x) x
    have s := ih (append b (f x) x).1 (fun i m => lim i (List.mem_cons_of_mem x m))
    rw [emit,List.length_cons,Nat.mul_succ]
    dsimp only
    omega

def start (l : List V) := emit (fun _ => 0) l (Buffer.empty (Buffer V))

theorem start_eq (l : List V) :
    tape (start l).1 = Tape.start l ∧ (start l).2+credit (start l).1 ≤ 2+96*l.length := by
  have h := emit_le (Buffer.empty (Buffer V)) (fun _ => 0) l (k := 0) (fun _ _ => le_rfl)
  simp only [start,emit_eq,tape_empty,Tape.start]
  exact ⟨True.intro,by simpa [credit_empty] using h⟩

end UMP.UnitSearch.Queues
