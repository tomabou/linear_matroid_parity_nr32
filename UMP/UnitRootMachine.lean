import UMP.UnitTokenBill
import UMP.UnitRootSetup
import UMP.UnitVectorRun

/-! # Actual root program on the packed level arrays -/
namespace UMP.UnitRoot
open UnitWall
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
open HI.Face.Stair HI.Face.Stair.Layout
variable {o : WallOutput s Z t j} {g b : ShellGroup s Z t j} {u : ↥(maxima s Z t j)}
open Stream.Bands
variable {z : Token n r N}
open Root.UnitStep Root.UnitStep.Stack
open scoped symmDiff
variable [DecidableEq F] {U : Book n r N}
variable {q d : ℕ} (seed : Rect.Seed F q d) (hq : 2 ≤ q) {C δ : ℝ}

def numberAt (U : Book n r N) (l : ℕ) (i : Number U l) : Fin (Fintype.card (Number U l)) :=
  Fin.cast (Fintype.card_fin _).symm i

theorem enumeration (U : Book n r N) : UnitBand.Covers (Number U) (enumerate U) :=
  fun _ => ⟨List.nodup_finRange _,fun _ => List.mem_finRange _⟩

theorem numbering_inj (U : Book n r N) (l : ℕ) : Function.Injective (numberAt U l) :=
  fun _ _ e => Fin.ext (congrArg (@Fin.val (Fintype.card (Number U l))) e)

def visit (B : Catalog n r N F) (D : Bank n r N F) (U : Book n r N) (j : ℕ) :
    Output B U j × ℕ :=
  UnitBand.Arrays.sweep F (fun l => (U l).size) (bottom B U j) (upper B U j) seed hq
    (numberAt U) (j+1) (queries U j) (matrix B D j)

theorem visit_eq (B : Catalog n r N F) (D : Bank n r N F) (U : Book n r N) (j : ℕ) :
    visit seed hq B D U j =
      UnitBand.pricedRun F (Number U) (bottom B U j) (upper B U j) (enumerate U)
        seed hq (numberAt U) (j+1) (queries U j) (matrix B D j) :=
  UnitBand.Arrays.sweep_eq F (fun l => (U l).size) (bottom B U j) (upper B U j) seed hq
    (numberAt U) (j+1) (queries U j) (matrix B D j)

/-- Instantiate only the scalar frames and extract the answer directly
from their source bits and pivot coordinates. No reference-device
constructor is involved in this evaluation. -/
def consume (B : Catalog n r N F) (D : Bank n r N F) (s : UMP.Selection n)
    (U : Book n r N) (j : ℕ)
    (f : UnitBand.Direct.Frame F (Site n r N) (Number U 0) (Number U (j+1))) :
    Logged.Outcome n r × ℕ × ℕ :=
  let z := f.execute (j+1) (queries U j) (matrix B D j)
  let out := z.1
  let xs := out.pivots.flatMap fun p => entrancesAt j (f.grid.points j p.1.1 p.1.2 p.2)
  let ys := collect B D xs
  let count := out.pivots.length
  let active := ((enumerate U 0).filter (f.mask out.table)).map (sourceAt U)
  (⟨toggle s ys,emitSet (bitmap active),count,out.visits⟩,z.2,
    10000*(1+n+r+(j+1)*(j+1)*(width n r N+1+count)+ys.length))

omit [DecidableEq F] in
theorem consume_rewrap (B : Catalog n r N F) (D : Bank n r N F) (s : UMP.Selection n)
    (U : Book n r N) (j : ℕ)
    (f : UnitBand.Direct.Frame F (Site n r N) (Number U 0) (Number U (j+1)))
    {W : Type} (e : W ≃ f.W) :
    consume B D s U j (f.rewrap e) = consume B D s U j f := by
  dsimp only [consume]
  rw [UnitBand.Direct.Frame.execute_rewrap]

def machine (B : Catalog n r N F) (D : Bank n r N F) (s : UMP.Selection n)
    (Z : Finset (Fin r)) (j : ℕ) :=
  let xs := tokens B D j
  let bins := Buckets.build (gradeAt B j) (j+2) (xs.filter (activeAt B j))
  let U := assemble Z j bins
  let f := UnitBand.Direct.layers (fun l => (U l).size) (bottom B U j) (upper B U j)
    seed hq (j+1)
  let z := consume B D s U j f
  (z.1,layoutFee B j xs.length + z.2.1 + z.2.2)

theorem machine_eq (B : Catalog n r N F) (D : Bank n r N F) (s : UMP.Selection n)
    (Z : Finset (Fin r)) (j : ℕ) :
    let U := book B D j Z
    let z := visit seed hq B D U j
    let out := readout s B D U j z.1
    machine seed hq B D s Z j =
      (out.1,layoutFee B j (tokens B D j).length + z.2 + out.2) := by
  dsimp only [machine]
  let U := book B D j Z
  obtain ⟨W,e,h⟩ := UnitBand.Direct.layers_eq (fun l => (U l).size)
    (bottom B U j) (upper B U j) seed hq (j+1)
  erw [h,consume_rewrap,UnitBand.Direct.levels_eq,consume,UnitBand.Direct.Frame.execute_eq]
  rfl

noncomputable def rootPrice (C δ : ℝ) (n r : ℕ) :=
  (15000000000+40000*C*(4*(r:ℝ))^δ)*(n:ℝ)*r

theorem rootPrice_pos (pos : 0 < C) (δ : ℝ) (n r : ℕ) :
    0 ≤ rootPrice C δ n r := by unfold rootPrice; positivity

theorem machine_price {a b e t : ℕ} (pos : 0 < C)
    (layout : a ≤ 1000000*(n*r)) (read : e ≤ 500000*(n*r))
    (scan : (b:ℝ) ≤ (20000000+54*C*(4*(r:ℝ))^δ)*↑(700*(n*r))*UnitBand.multiple t) :
    (↑(a+b+e):ℝ) ≤ rootPrice C δ n r * UnitBand.multiple t := by
  have one := UnitBand.one_le t
  have extra : 0 ≤ C*(4*(r:ℝ))^δ*(n:ℝ)*r*UnitBand.multiple t := by positivity
  have le := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ (n:ℝ)*r)
  have x : (a:ℝ) ≤ 1000000*(n*r:ℝ) := by exact_mod_cast layout
  have y : (e:ℝ) ≤ 500000*(n*r:ℝ) := by exact_mod_cast read
  unfold rootPrice
  push_cast at scan ⊢
  linarith only [scan,x,y,le,extra,show 0 ≤ (n:ℝ)*r by positivity]

end UMP.UnitRoot
