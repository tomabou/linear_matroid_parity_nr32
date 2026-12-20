import UMP.UnitCellIndex
import UMP.UnitColumn

/-! # Materialized sparse columns with a separate presence bit -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)


abbrev Space (F : Type) := Buffers (Bool × F)

structure Column (F : Type) where
  used : ℕ
  buf : Space F
  keys : List ℕ

def start (b : Space F) : Column F := ⟨0,b,[]⟩

def decode (x : Bool × F) : Option F := if x.1 then some x.2 else none

structure Holds (h : ℕ) (c : UnitColumn F) (z : Column F) : Prop where
  keys : z.keys = c.keys
  off : ∀ i, h ≤ i → c.read i = none
  image : ∃ s : Scratch (Fin h) (Bool × F), Packed Fin.val s z.buf ∧
    s.size = z.used ∧ ∀ i, decode (s.get (fun _ => (false,0)) i) = c.read i.val

variable {b : Space F} {c : UnitColumn F} {z : Column F}

omit [DecidableEq F] in
theorem initial (lim : h ≤ b.1.size) : Holds h ∅ (start b) := by
  refine ⟨rfl,fun _ _ => rfl,beginAt Fin.val b,begin_packed (fun i => i.isLt.trans_le lim),rfl,?_⟩
  intro x
  rw [begin_read]
  rfl

/-- Zero is a legitimate value. The presence test is independent of it. -/
def get (h : ℕ) (z : Column F) (i : ℕ) :=
  let e := Code.lt.run A (i,h)
  if e.1 then
    let v := ProbeCell.fetch A z.buf i z.used (false,(0:F))
    (decode v.1,e.2+1+v.2+2)
  else (none,e.2+1)

theorem get_eq (u : Holds h c z) (i : ℕ) :
    (get A h z i).1 = c.read i ∧ (get A h z i).2 ≤ 24 := by
  by_cases l : i < h
  · obtain ⟨s,ok,size,items⟩ := u.image
    have g := ok.value_eq Fin.val_injective ⟨i,l⟩ (fun _ => (false,0))
    change value z.buf i s.size (false,0) = _ at g
    rw [size] at g
    obtain ⟨eq,pay⟩ := ProbeCell.fetch_spec A z.buf i z.used (false,(0:F))
    simp only [get,Code.run,decide_eq_true l,ite_true,eq,g,items,true_and]
    omega
  · simp [get,Code.run,l,u.off _ (le_of_not_gt l)]

end UMP.UnitCost.Columns
