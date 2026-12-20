import UMP.UnitTransferBook

/-!
# Auditing the reverse transfer of a single wall

The output includes every page, in the original order. The candidate
charge and the other scalar charges recorded by the sweep are identical.
At most one fifth of the sheet allowance is needed for all the expansions
in UnitTransferBatch.
-/
namespace UMP.UnitCost.Transfer
open UnitWall UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
open HI.Reverse.ExternalBuds Shell.Chain Shell.Chain.Probe
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r m N j : ℕ} {s : UMP.Selection n}
    (A : PairMatrix F r n) {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {p : ID n r N} {B : Catalog n r N F} {prev : Cache n r N F}
    {D : Bank n r N F}

def replace (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)
    (f : Fin m → UnitWall.Ticket n r N) (es : List (Arc n r N))
    (M : Matrix (Position m) (Position m) F) : Sheets m × ℕ :=
  let b := p.1
  let u := (B.info p).start
  let l := (B.info p).room
  let t := u+l-(b+1)
  let g := gradeAt B p f (2*b+1)
  let front := descend B D p f es l
  let back := history A (panelAxis f) M g b (flagsAt b u front) (upperArcs B p f es t) t
  (⟨front,back.1⟩,back.2)

theorem replace_spec (ph : (B.info p).start ≤ p.1)
    (f : Fin m → UnitWall.Ticket n r N) (es : List (Arc n r N))
    (M : Matrix (Position m) (Position m) F) :
    let z := replace A B D p f es M
    let o := sheets B D p f es M
    z.1 = o ∧ 5*z.2 ≤ o.price (B.info p).room := by
  let b := p.1
  let u := (B.info p).start
  let l := (B.info p).room
  let t := u+l-(b+1)
  let g := gradeAt B p f (2*b+1)
  let front := descend B D p f es l
  have le : t*(2*m+2) ≤ (l+1)*(2*m+2) := by
    apply Nat.mul_le_mul_right
    dsimp only [t,l,u,b]; omega
  obtain ⟨e,c⟩ := history_spec A (panelAxis f) M g b (flagsAt b u front)
    (upperArcs B p f es t) t
  dsimp only [g,front,t,l,u,b] at e c le
  dsimp only [replace,UnitWall.sheets,Sheets.price]
  rw [e]
  exact ⟨rfl,by omega⟩

end UMP.UnitCost.Transfer
