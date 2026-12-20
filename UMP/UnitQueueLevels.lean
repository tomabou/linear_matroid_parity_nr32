import UMP.UnitQueueAccess

/-! # Growing the outer directory with empty queues -/
namespace UMP.UnitSearch.Queues
variable {V X : Type}


open Finset
abbrev Levels (V : Type) := Buffer (Buffer V)
variable (b : Levels V)

def row (i : ℕ) := (b.peek i).getD (Buffer.empty V)

def credit := b.credit + ∑ i ∈ range b.used, (row b i).credit

theorem row_empty : row (Buffer.empty (Buffer V)) = fun _ => Buffer.empty V := by
  funext i; simp [row,Buffer.peek_empty]

theorem credit_empty : credit (Buffer.empty (Buffer V)) = 0 := by
  simp [credit,Buffer.credit,Buffer.empty]

def next (b : Levels V) := b.push (Buffer.empty V)

theorem row_next : row (next b).1 = row b := by
  funext i
  rw [row,row,next,Buffer.peek_push]
  split
  · next e => rw [e,b.beyond le_rfl]; rfl
  rfl

theorem next_le : (next b).2 + credit (next b).1 ≤ 32 + credit b := by
  have e := b.push_price (Buffer.empty V)
  rw [credit,row_next,next,Buffer.pushed,sum_range_succ]
  rw [show (row b b.used).credit = 0 by
    rw [row,Buffer.beyond _ le_rfl];rfl]
  unfold credit
  omega

def fill : ℕ → Levels V → Levels V × ℕ
  | 0,z => (z,1)
  | k+1,z =>
    let t := next z
    let r := fill k t.1
    (r.1,t.2+4+r.2)

theorem fill_eq (k : ℕ) : row (fill k b).1 = row b ∧ (fill k b).1.used = b.used+k ∧
    (fill k b).2+credit (fill k b).1 ≤ 1+36*k+credit b := by
  induction k generalizing b with
  | zero => exact ⟨rfl,rfl,le_rfl⟩
  | succ k ih =>
    obtain ⟨e,n,w⟩ := ih (next b).1
    have le := next_le b
    have eq : (next b).1.used = b.used+1 := b.pushed _
    dsimp only [fill]
    exact ⟨e.trans (row_next _),by omega,by omega⟩

/-- Extending the directory up to index i costs at most 36(i+1)+1
amortized, including every newly introduced empty row. -/
def ensure (b : Levels V) (i : ℕ) := fill (i+1-b.used) b

theorem ensure_eq (i : ℕ) :
    row (ensure b i).1 = row b ∧ i < (ensure b i).1.used ∧
    (ensure b i).2+credit (ensure b i).1 ≤ 1+36*(i+1)+credit b := by
  obtain ⟨e,n,w⟩ := fill_eq b (i+1-b.used)
  unfold ensure
  exact ⟨e,by omega,by omega⟩

end UMP.UnitSearch.Queues
