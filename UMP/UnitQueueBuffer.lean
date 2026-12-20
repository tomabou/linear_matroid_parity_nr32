import UMP.UnitTape

/-! # An explicit growable vector with all allocations charged -/
namespace UMP.UnitSearch.Queues
variable {V X : Type}


structure Buffer (X : Type) where
  used : ℕ
  data : Array X
  fits : used ≤ data.size
  cap : data.size ≤ 2*used

namespace Buffer

def empty (X : Type) : Buffer X := ⟨0,#[],le_rfl,le_rfl⟩

def peek (b : Buffer X) (i : ℕ) : Option X :=
  if i < b.used then b.data[i]? else none

/-- Replace each full buffer of length n by 2n+1 cells. The new
element is written into every unused position. No value of X needs
to be selected by an inhabitance assumption. -/
def push (b : Buffer X) (x : X) : Buffer X × ℕ :=
  if h : b.used < b.data.size then
    (⟨b.used+1,b.data.set b.used x,by simpa,by simp; have := b.cap; omega⟩,8)
  else
    let a := Array.ofFn fun i : Fin (2*b.used+1) => b.data[i.val]?.getD x
    (⟨b.used+1,a,by simp [a]; omega,by simp [a]⟩,10+6*(2*b.used+1))

/-- Writes to unused slots are suppressed. -/
def put (b : Buffer X) (i : ℕ) (x : X) : Buffer X :=
  if h : i < b.used then
    ⟨b.used,b.data.set i x (h.trans_le b.fits),by simpa using b.fits,by simpa using b.cap⟩
  else b

def credit (b : Buffer X) := 12*(2*b.used-b.data.size)

variable (b : Buffer X)

theorem peek_empty (i : ℕ) : (empty X).peek i = none := by simp [peek,empty]

theorem pushed (x : X) : (b.push x).1.used = b.used+1 := by unfold push; split <;> rfl

theorem push_price (x : X) : (b.push x).2+(b.push x).1.credit ≤ 32+b.credit := by
  have le := b.fits
  have cap := b.cap
  simp only [push,credit]
  split <;> simp only [Array.size_set,Array.size_ofFn] <;> omega

theorem put_price (i : ℕ) (x : X) :
    (b.put i x).used = b.used ∧ (b.put i x).credit = b.credit := by
  unfold put
  split <;> simp [credit]

end Buffer

end UMP.UnitSearch.Queues
