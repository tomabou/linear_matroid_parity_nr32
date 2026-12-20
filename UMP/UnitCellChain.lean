import UMP.UnitCellLoops
import UMP.UnitStepCode

/-! # Both phase loops with explicit numerical scratch -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

variable {q d : ℕ} (R : Rect.Seed F q d) (hq : 2 ≤ q)
    {b : Buffers F}

def firstAt (b : Buffers F) (i : ℕ) (x : Encoded F) :=
  let u := packedRun A R hq b ((false,i+2),x)
  (u.1.1,11+u.2+1+1+1)

def lastAt (b : Buffers F) (_ : ℕ) (x : Encoded F) :=
  let u := packedRun A R hq b ((true,0),x)
  (u.1,5+u.2+1)

theorem first_le (size : Sized n r b) (i : ℕ) (x : Encoded F) :
    Cheaper b.2.size (firstAt A R hq b i x) (Phased.firstAt R hq r n i x) := by
  intro h
  dsimp only [firstAt,Phased.firstAt] at h ⊢
  obtain ⟨out,cost⟩ := packedRun_spec A R hq size ((false,i+2),x) (by omega)
  rw [out]
  exact ⟨rfl,by omega⟩

theorem last_le (size : Sized n r b) (i : ℕ) (x : Encoded F) :
    Cheaper b.2.size (lastAt A R hq b i x) (Phased.lastAt R hq r n i x) := by
  intro h
  dsimp only [lastAt,Phased.lastAt] at h ⊢
  obtain ⟨out,cost⟩ := packedRun_spec A R hq size ((true,0),x) (by omega)
  exact ⟨out,by omega⟩

def chain (b : Buffers F) (x : Phased.Start F) :=
  let u := iterate (firstAt A R hq b) (List.range' 0 x.1) x.2
  let v := stopping (lastAt A R hq b) (List.range' 0 (r/2+1)) u.1
  (v.1.1,(1+1+1+u.2)+(11+1+1+v.2+1+1)+1)

theorem chain_le (size : Sized n r b) (x : Phased.Start F) :
    Cheaper b.2.size (chain A R hq b x) (Phased.exe R hq r n x) := by
  intro h
  dsimp only [chain,Phased.exe,Phased.sweep,Phased.finish] at h ⊢
  obtain ⟨out,cost⟩ := iterate_le (first_le A R hq size) (List.range' 0 x.1) x.2 (by omega)
  rw [out]
  obtain ⟨last,pay⟩ := stopping_le (last_le A R hq size) (List.range' 0 (r/2+1))
    (iterate (Phased.firstAt R hq r n) (List.range' 0 x.1) x.2).1 (by omega)
  rw [last]
  exact ⟨rfl,by omega⟩

end UMP.UnitCost.ProbeCell
