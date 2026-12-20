import UMP.UnitCellRun

/-!
# Reversal with the same packed numerical buffer

Axis setup is charged at the same place as in backwards. The drop
checks, including skipped entries, belong to the two journal scans in
freeze. The stored entry is thin, so the membership mask is the
constant false and no snapshots of old masks are needed.
-/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

open Frozen

abbrev Journal (n r N : ℕ) := List (Step2 (Site n r N) × Site n r N)

def retract (e : Encoded F) (ax : Lanes (Site n r N)) (idx : Site n r N → List (Site n r N))
    (drop : Pivot (Site n r N) → Bool) : ℕ → Buffers F → Journal n r N → Output F
  | i,b,[] => ((i,b),0)
  | i,b,(d,k)::l =>
    if drop d.pivot then
      let xs := undoAxis ax idx d
      let v := applyEdits A e b i .off d k true xs
      let z := retract e ax idx drop v.1.1 v.1.2 l
      (z.1,200*(xs.length+1)+v.2+z.2)
    else retract e ax idx drop i b l

structure Restored (g : Grid (Site n r N) F) (b : Buffers F)
    (v : Grid (Site n r N) F × ℕ) (z : Output F) : Prop where
  image : Image v.1 z.1.2
  count : z.1.1 = v.1.cells.size
  base : v.1.base = g.base
  space : z.1.2.2.size = b.2.size
  used : v.1.cells.size ≤ g.cells.size+v.2
  fee : z.2 ≤ v.2

variable {T : Stored.Packed F s Z} {g : Grid (Site n r N) F} {b : Buffers F}

omit [Field F] [DecidableEq F] in
theorem append {v w : Grid (Site n r N) F × ℕ} {x y : Output F}
    (h : Next g b v x) (t : Restored v.1 x.1.2 w y) (fee : ℕ) :
    Restored g b (w.1,fee + 80*v.2 + w.2) (y.1,fee+x.2+y.2) := by
  refine ⟨t.image,t.count,t.base.trans h.base,t.space.trans h.space,?_,?_⟩
  · have := h.used; have := t.used; dsimp only; omega
  · exact Nat.add_le_add (Nat.add_le_add_left h.fee fee) t.fee

theorem retract_spec (rep : Image g b) (init : g.base = origin T N)
    (ax : Lanes (Site n r N)) (idx : Site n r N → List (Site n r N))
    (drop : Pivot (Site n r N) → Bool) (l : Journal n r N)
    (room : g.cells.size + (backwards ax idx drop g (l.map thin)).2 ≤ b.2.size) :
    Restored g b (backwards ax idx drop g (l.map thin))
      (retract A (encode s Z T) ax idx drop g.cells.size b (l.map thin)) := by
  induction l generalizing b g with
  | nil => exact ⟨rep,rfl,rfl,rfl,le_rfl,le_rfl⟩
  | cons p l ih =>
    obtain ⟨d,k⟩ := p
    let w := (thin (d,k)).1
    have pair : thin (d,k) = (w,k) := rfl
    simp only [List.map_cons,pair,backwards] at room ⊢
    rw [retract]
    split
    · rename_i run
      rw [ite_eq_left run] at room
      let xs := undoAxis ax idx w
      let v := g.kernel w k true xs
      let t := applyEdits A (encode s Z T) b g.cells.size .off w k true xs
      have first : Next g b v t := kernel A rep init (reverse k d) k true xs (by
        change g.cells.size + (g.kernel w k true xs).2 ≤ b.2.size
        unfold xs; omega)
      have second : v.1.cells.size + (backwards ax idx drop v.1 (l.map thin)).2 ≤
          t.1.2.2.size := by
        rw [first.space]
        have := first.used
        unfold v xs at this ⊢
        omega
      have last := ih first.image (first.base.trans init) second
      have joined := append first last (200*(xs.length+1))
      rw [← first.count] at joined
      exact joined
    · rename_i skip
      rw [ite_eq_right skip] at room
      exact ih rep init room

end UMP.UnitCost.ProbeCell
