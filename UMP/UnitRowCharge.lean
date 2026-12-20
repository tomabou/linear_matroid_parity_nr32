import UMP.UnitRowPack

/-!
# All scalar charges of a single postorder step

In addition to the two measured sweeps and the individual sparse
searches we pay for the input scans. Each height search reads at
most the capacity of that child. The cross loop emits both oriented
tiles, guarding an empty inner list. Thus a scan of prior endpoints
is charged only when a pair is emitted. The quadratic term in the
number of lengths covers all suffix pointer drops in the menu.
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
open Shell.TreeBasis HI.Face.Stair.Layout Stream
variable [DecidableEq F]

def visits (B : Catalog n r N F) (p : ID n r N) :=
  ((B.children p).map fun q => 1+(B.info q).cap).sum

def installRows (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) :
    (ℕ → Row n r N F) × ℕ :=
  let l := (B.info p).room
  let z := serve B D p
  let ys := harvest D l z.1
  let raw := 1 + visits B p + (tickets B D p).length + (arcs B D p).length + l*l
  (ys.1,z.2+ys.2+100000*raw)

private theorem overhead {l m e a b v z : ℕ} (small : l ≤ 2*j)
    (work : a ≤ 50000*((l+1)*(2*m+2)+z))
    (solve : b ≤ 4000000*((j+1)*(m+l)+e)) :
    a+b+100000*(1+v+m+2*e+l*l) ≤
      10000000*((j+1)*(m+l+1)+e+v+z) := by
  have lm := Nat.mul_le_mul (show l+1 ≤ 2*(j+1) by omega) (le_refl (2*m+2))
  have sq := Nat.mul_le_mul_right l small
  have up := work.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right lm _))
  clear work lm
  ring_nf at up sq solve ⊢
  omega

namespace Here
variable {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here h t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem installRows_price :
    let H := B.atlas.set p
    let f := frame s Z t j H prev
    let v := Join.finalBatch s Z t j H prev (ds.map Step2.pivot) f
    let l := limit s Z t j H
    (installRows B D p).2 ≤ 10000000*((j+1)*(f.records.length+l+1)+
      (f.pairs.length+f.spokes.length+f.links.length)+visits B p+v.2) := by
  intro H f v l
  have arc : (arcs B D p).length = 2*(f.pairs.length+f.spokes.length+f.links.length) := by
    rw [← List.length_map (f:=unfoldArc s Z t j prev B D p),w.arcs_eq,Bands.arcs_length]
  have z := w.solving h good big hit
  rw [w.room] at z
  have wid : (tickets B D p).length = f.records.length := w.width
  dsimp only [installRows,harvest]
  rw [arc,wid,w.room]
  exact overhead (w.low_limit h good big hit) (w.served h good big hit).2 z

end Here
end UMP.UnitWall
