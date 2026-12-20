import UMP.UnitAxisIndex
import UMP.UnitAtlas

/-! # Two-word wall addresses and a bounded domain for the entire diary -/
namespace UMP.UnitWall.Packed
open UnitSearch HI HI.Config HI.PhaseLink HI.PhaseLink.Reduced
open UnitFold.Packed
set_option synthInstance.maxSize 4096
variable {K X F : Type} {n r N : ℕ}

abbrev Site (n r N : ℕ) := Node n r N

def place (n r N : ℕ) : Range (Site n r N) :=
  ⟨width n r N,wallID,wallID_inj⟩

theorem place_fit (x : Site n r N) : (place n r N).Fits x := wallID_lt x

def slot (p : Slot (Site n r N)) := p.1 * width n r N + wallID p.2

theorem left {p q : Slot (Site n r N)} (h : p.1 < q.1) : slot p < slot q := by
  have le := Nat.mul_le_mul_right (width n r N) (show p.1+1 ≤ q.1 from h)
  have w : wallID p.2 < width n r N := wallID_lt p.2
  rw [Nat.succ_mul] at le
  unfold slot
  omega

theorem injective : Function.Injective (slot (n:=n) (r:=r) (N:=N)) := by
  intro p q e
  have f : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with h|h|h
    · exact False.elim ((left h).ne e)
    · exact h
    exact False.elim ((left h).ne e.symm)
  unfold slot at e
  rw [f] at e
  exact Prod.ext f (wallID_inj (Nat.add_left_cancel e))

def slots (a : Atlas (Site n r N)) : Range (Slot (Site n r N)) :=
  ⟨width n r N * (a.rows.size+1),slot,injective⟩

variable {a : Atlas (Site n r N)} {p : Slot (Site n r N)}

theorem fits (h : p.1 < a.rows.size) : (slots a).Fits p := by
  have le := Nat.mul_le_mul_right (width n r N) (show p.1+1 ≤ a.rows.size from h)
  have w : wallID p.2 < width n r N := wallID_lt p.2
  change p.1 * width n r N + wallID p.2 < width n r N * (a.rows.size+1)
  rw [Nat.succ_mul] at le
  rw [Nat.mul_comm (width n r N) _,Nat.succ_mul]
  omega

theorem ring_fit (h : p ∈ a.ring) : (slots a).Fits p :=
  fits (Atlas.emitted.mp h).1

end UMP.UnitWall.Packed
