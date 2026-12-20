import UMP.HIReducedFrameGate

/-! # The reduced table as a common value for every wall and the root

This definition specifies the reference state only. The implementation computes
it by the sparse scan in `Heads.fastFreeze`. -/
namespace UMP.HI.Reverse.Schur
open Frozen Dictionary PhaseLink PhaseLink.Reduced
variable {F : Type} [Field F] {n r N : ℕ} (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (ps : List (Pivot (Node n r N)))

def freeze : State (Node n r N) F :=
  {t with A := reduced (setup s Z N) t j ps}

theorem freeze_eq :
    freeze s Z t j ps = {t with A := reduced (setup s Z N) t j ps} := rfl

end UMP.HI.Reverse.Schur
