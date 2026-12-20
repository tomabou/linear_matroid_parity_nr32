import UMP.UnitTrails
import UMP.UnitClasses

/-!
# HI level queues backed by indexed slots

The scheduler only consults the current width and already populated
positions. The other slots never have to be cleared or initialized.
Appending a vertex takes one slot write and one length update.
-/

namespace UMP.UnitSearch
open HI HI.Config

structure Tape (V : Type) where
  width : ℕ → ℕ
  slot : ℕ → ℕ → Option V

namespace Tape
variable {V : Type}

def empty (V : Type) : Tape V := ⟨fun _ => 0,fun _ _ => none⟩

def read (t : Tape V) (i j : ℕ) : Option V :=
  if j < t.width i then t.slot i j else none

def append (t : Tape V) (i : ℕ) (x : V) : Tape V :=
  ⟨Function.update t.width i (t.width i + 1),
    Function.update t.slot i (Function.update (t.slot i) (t.width i) (some x))⟩

def emit (f : V → ℕ) : List V → Tape V → Tape V
  | [], t => t
  | x :: xs,t => emit f xs (t.append (f x) x)

def start (xs : List V) := emit (fun _ => 0) xs (empty V)

/-- A canonical view. -/
def tape (v : VL V) : Tape V := ⟨v.size,v.read⟩

@[simp] theorem width_eq (v : VL V) : (tape v).width = v.size := rfl

@[simp] theorem read_eq (v : VL V) : (tape v).read = v.read := by
  funext i j
  rw [read]
  split
  · rfl
  · next h => exact (VL.vacant (Nat.le_of_not_lt h)).symm

theorem append_eq (v : VL V) (f : V → ℕ) (x : V) :
    (tape v).append (f x) x = tape (v.push [x] f) := by
  simp only [append,tape,Tape.mk.injEq]
  constructor
  · funext i
    by_cases e : i = f x
    · subst i
      simp [VL.size,VL.push]
    · simp [VL.size,VL.push,e,Ne.symm e]
  · funext i j
    by_cases e : i = f x
    · subst i
      simp only [Function.update_self,VL.read,VL.push,List.filter_cons,beq_self_eq_true,
        ite_true,List.filter_nil]
      change Function.update ((v.bucket (f x))[·]?) (v.bucket (f x)).length (some x) j = _
      by_cases lt : j < (v.bucket (f x)).length
      · rw [Function.update_of_ne lt.ne,List.getElem?_append_left lt]
      rw [List.getElem?_append_right (Nat.le_of_not_lt lt)]
      by_cases eq : j = (v.bucket (f x)).length
      · simp [eq]
      rw [Function.update_of_ne eq,List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by simp; omega)]
    · simp [VL.read,VL.push,e,Ne.symm e]

theorem emit_eq (v : VL V) (f : V → ℕ) (xs : List V) :
    emit f xs (tape v) = tape (v.push xs f) := by
  induction xs generalizing v with
  | nil =>
    rw [emit,show v.push [] f = v by simp [VL.push]]
  | cons x xs ih =>
    rw [emit,append_eq,ih]
    congr 1
    unfold VL.push
    congr 1
    funext i
    by_cases e : f x = i <;> simp [e]

theorem start_eq (xs : List V) : start xs = tape (VL.init xs) := by
  have e : empty V = tape (VL.init []) := by
    simp only [empty,tape,Tape.mk.injEq]
    constructor
    · funext i; simp [VL.size,VL.init]
    · funext i j; simp [VL.read,VL.init]
  rw [start,e,emit_eq]
  congr 1
  unfold VL.push VL.init
  congr 1
  funext i
  by_cases h : i = 0
  · simp [h]
  · simp [h,Ne.symm h]

theorem assign (v : VL V) (l : List V) (f : V → Trail V) (c : Config V)
    (ps : V → List V) (h : ∀ z ∈ l, f z = trail c (ps z)) :
    emit (fun z => (f z).level) l (tape v) = tape (v.assign l c.real ps) := by
  rw [emit_eq,VL.assign]
  congr 1
  unfold VL.push
  congr 1
  funext i
  congr 1
  apply List.filter_congr
  intro z hz
  dsimp only
  rw [h z hz]
  rfl

end Tape
end UMP.UnitSearch
