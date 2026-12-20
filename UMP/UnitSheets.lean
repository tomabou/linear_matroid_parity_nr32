import UMP.UnitAxisBook
import UMP.UnitFrontDrive

/-!
# The two tapes for all recovery requests at one wall

The only requested complementary flags are strictly between the two
end grades. Likewise, all physical queries into a saved tape lie in
its stored interval. No fallback dense sweep occurs in this algorithm.
-/
namespace UMP.UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}
open Shell.Chain Shell.Chain.Probe
variable {m : ℕ}

abbrev Upper (m : ℕ) := (Sweep.Pages m × ℕ) × ℕ

def flagsAt (b u : ℕ) (front : Front.Trace m) (x : ℕ) :=
  front.masks[Front.back b u (x-(b+1))]?.getD (fun _ => false)

theorem book_congr {key : Position m → ℕ} {M : Matrix (Position m) (Position m) F}
    [DecidableEq F] {g : Position m → ℕ} {b top : ℕ} {es : ℕ → List (ℕ × ℕ)}
    {f r : ℕ → Position m → Bool} (eq : ∀ i < top, f (b+1+i) = r (b+1+i)) :
    UnitFold.book key M g b f es top = UnitFold.book key M g b r es top := by
  induction top with
  | zero => rfl
  | succ i ih =>
    rw [UnitFold.book,UnitFold.book,ih (fun j m => eq j (Nat.lt_succ_of_lt m)),eq i (by omega)]

structure Sheets (m : ℕ) where
  front : Front.Trace m
  back : Upper m

/-- Ordinal zero for a missing key, followed by at most one ordinal
per physical position. The two flags of an upper row multiply the
allocated number of cells by four. -/
def panelAxis (f : Fin m → Ticket n r N) : UnitFold.Packed.Axis (foldKey f) where
  space := ⟨(positions m).length+1,id,Function.injective_id⟩
  small := by
    intro x
    simp only [foldKey,Sweep.cells_eq]
    exact (ordinal f (code f x)).isLt

def sheets [DecidableEq F] (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)
    (f : Fin m → Ticket n r N) (es : List (Arc n r N))
    (M : Matrix (Position m) (Position m) F) : Sheets m :=
  let b := p.1
  let u := (B.info p).start
  let l := (B.info p).room
  let t := u+l-(b+1)
  let g := gradeAt B p f (2*b+1)
  let front := descend B D p f es l
  let back := (panelAxis f).book M g b (flagsAt b u front) (upperArcs B p f es t) t
  ⟨front,back⟩

def Sheets.left (z : Sheets m) (l i : ℕ) := z.front.tape.history.drop (l-i)

def Sheets.right (z : Sheets m) (u l b i : ℕ) := z.back.1.1.drop (u+l-(b+1)-(i-(b+1)))

/-- The direct directories, physical scans, event logs, predecessor
lists and row preparation are paid by fixed scalar allowances.
The stage and raw descriptor streams are charged outside the sweep. -/
def Sheets.price (z : Sheets m) (l : ℕ) :=
  50000 * ((l+1)*(2*m+2) + z.front.events +
    (z.back.2 + z.back.1.2 + Sweep.size z.back.1.1))

end UMP.UnitWall
