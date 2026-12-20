import UMP.ThreePanelStep
import UMP.RootStackList
import UMP.StoredFast
import UMP.StoredPanel
import UMP.Layers

/-!
# One sweep, one dictionary exchange

Only the list of five labels per success is needed to recover the answer.
No list of intermediate selections is used by the executable.
-/
namespace UMP.Dictionary.Three.Batch
open Matrix Finset Sum Augment Root.UnitStep.Stack
variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}
  {s t : Selection n} {Z W : Finset (Fin r)} {A : PairMatrix F r n}

def applyHit (w : Selection n × Finset (Fin r)) (p : Hit s Z) :=
  (change w.1 p.1.1.1 p.2.1.1 p.2.1.2, drop w.2 p.2.2.1.1 p.2.2.1.2)

structure Output (F : Type) (r n : ℕ) where
  chosen : Selection n
  active : Finset (Fin r)
  table : Stored.Packed F chosen active
  hits : ℕ
  visits : ℕ

def finish (M : Data s Z F) : Output F r n :=
  let z := run s Z (startBank M)
  let w := z.pivots.foldl applyHit (s,Z)
  ⟨w.1,w.2,Stored.pack (Stored.restore s w.1 Z w.2 M),z.pivots.length,z.visits⟩

def Result (A : PairMatrix F r n) (s : Selection n) (Z : Finset (Fin r)) (z : Output F r n) :
    Prop :=
  (∃ l, Layers.Segment A s 2 (l,z.chosen) ∧ l.length = z.hits ∧ (s :: l).getLast? = some z.chosen) ∧
  (∃ h : Completed A z.chosen z.active, Stored.unpack z.table = fundamental h) ∧
  z.active ⊆ Z ∧ (Z \ z.active).card = 2*z.hits ∧ distance s z.chosen = 3*z.hits ∧
  z.visits ≤ 2*r + 4*n + 20*n*r

end UMP.Dictionary.Three.Batch
