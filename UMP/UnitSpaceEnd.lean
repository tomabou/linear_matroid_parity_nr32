import UMP.UnitSpaceValid
import UMP.UnitSpaceBody

/-! # Reusing the numerical workspace across all successful long paths -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

open Dictionary Augment Cover Layers HI.Config
variable {q d m a k : ℕ} (R : Rect.Seed F q d) (hq : 2 ≤ q)
    {b : Buffers F} {T : Stored.Packed F s Z}

def BoundedBy (z y : X × ℕ) := z.1 = y.1 ∧ z.2 ≤ y.2

theorem continues {p t : ℕ → X → (X × Bool) × ℕ} {i f : ℕ} {x : X}
    (hd : BoundedBy (p i x) (t i x))
    (tl : BoundedBy (stopping p (List.range' (i+1) f) (t i x).1.1)
      (stopping t (List.range' (i+1) f) (t i x).1.1)) :
    BoundedBy (stopping p (List.range' i (f+1)) x) (stopping t (List.range' i (f+1)) x) := by
  obtain ⟨same,le⟩ := hd
  obtain ⟨out,cost⟩ := tl
  simp only [List.range'_succ,stopping,same]
  split
  · exact ⟨rfl,Nat.add_le_add_right le _⟩
  · exact ⟨out,Nat.add_le_add (Nat.add_le_add_right le _) cost⟩

/-- The caller may supply an unrelated pair of arrays at each index.
This allows either reuse of dirty memory or a different region. -/
theorem repeated_terminal {buf : ℕ → Buffers F} (space : ∀ i, Room n r m (buf i))
    (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (cap : FitsSize n r m) (i f : ℕ) :
    BoundedBy (stopping (fun j => lastAt A R hq (buf j) j) (List.range' i f) (encode s Z T))
      (Phased.finish R hq r n i f (encode s Z T)) := by
  have hn : 0 < n := by have := dim ad; have := ad.1; omega
  induction f generalizing i s Z with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ f ih =>
    unfold Phased.finish
    apply continues
    · exact (space i).last A R hq ad h good cap i
    rw [(Phased.lastAt_spec R hq hn T i).1]
    obtain ⟨g,update⟩ := single_valid A R hq ad h good cap
    exact ih g update (i+1)

end UMP.UnitCost.ProbeCell
