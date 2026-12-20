import UMP.UnitCellState

/-!
# Isolating the part of a successful action reserved for the second
# adjacency test or the temporary group marks

The first test is in the cell allowance. The second test, only in
grow, is in its fixed entrance fee. In a shrink the mark loop is
charged per new label, starting with a single constant allowance.
The sort fee, all the path-copy work and the directory fee are left
intact. No reservation or allocation depends on the upcoming pivot.
-/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)
open HI.Meter
variable {T : Stored.Packed F s Z} {m : Mem n r N F} {b : Buffers F} {u : Array Bool}

inductive Request (n r N : ℕ)
  | grow (y z : Site n r N) (work : ℕ)
  | merge (arms : Arms (Site n r N))

structure Job (n r N : ℕ) where
  guard : Condition
  marked : Array Bool
  reset : List (Site n r N)
  work : ℕ

namespace Request

def openJob (p : Desk (Site n r N)) (u : Array Bool) (d : Step2 (Site n r N)) :
    Request n r N → Job n r N
  | .grow y z w =>
    ⟨.ends (wallID y) (wallID z) (wallID d.bud) (wallID d.tip),u,[],w⟩
  | .merge arms =>
    let l := arms.groups p.dir.name
    let v := paint A true u l
    ⟨names p v.1 d,v.1,l,v.2⟩

def idle : Request n r N → ℕ
  | .grow _ _ w => w
  | .merge _ => 0

def part (pivot : Option (Step2 (Site n r N) × Site n r N)) : Request n r N → ℕ
  | .grow .. => 200
  | .merge arms => if pivot.isSome then 36+34*arms.arr.length else 0

structure Covers (p : Desk (Site n r N)) (u : Array Bool) (req : Request n r N)
    (w : Act (Site n r N)) : Prop where
  reserve : req.part w.pivot ≤ w.price
  miss : w.pivot = none → req.idle ≤ req.part none
  hit : ∀ d k, w.pivot = some (d,k) →
    let h := req.openJob A p u d
    let z := paint A false h.marked h.reset
    Flags h.guard d.inside ∧ Clear n r N z.1 ∧ h.work + z.2 ≤ req.part (some (d,k))

variable (p : Desk (Site n r N)) (c : Config (Site n r N)) (x y : Site n r N) (k : ℕ)

theorem forGrow (clear : Clear n r N u) (both : Bool) (w : ℕ) (pay : w ≤ 170) :
    Covers A p u (.grow y (c.mate y) w) (UnitSearch.grow c p k x y both) := by
  refine ⟨?_,fun _ => pay.trans (show 170 ≤ 200 by decide),?_⟩
  · cases both <;> simp [part,UnitSearch.grow] <;> omega
  · intro d t eq
    cases both
    · simp [UnitSearch.grow] at eq
    simp [UnitSearch.grow] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨immediate c p x y,clear,show w+1 ≤ 200 by omega⟩

theorem forJoint (clear : Clear n r N u) (arms : Arms (Site n r N)) (walk : ℕ) :
    Covers A p u (.merge arms) (shrinkAt p c k x y arms walk) := by
  refine ⟨?_,fun _ => le_rfl,?_⟩
  · have len (q : Desk (Site n r N)) :
        (sorted p.guide q.dead arms).1.length = arms.arr.length := by
      simp [UnitSearch.sorted,UnitOrder.stable_eq]
    unfold shrinkAt
    split
    · cases arms.high.head? with
      | none => exact Nat.zero_le _
      | some g =>
        simp only [assemble,part,Option.isSome_some,ite_true,len]
        rw [Nat.add_mul]
        omega
    · exact Nat.zero_le _
  · intro d t eq
    unfold shrinkAt at eq
    split at eq
    · cases e : arms.high.head? with
      | none => simp [e] at eq
      | some g =>
        simp only [e,assemble,Option.some.injEq,Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact joined A c p arms.left g arms clear
    · simp [assemble] at eq

end Request
end UMP.UnitCost.ProbeCell
