import UMP.UnitForestCorrect

/-!
# Batch cost of all the selected witnesses

Only vertices incur the extra length factor. In particular it is
important to keep this factor off the entries coming from contacts.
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

omit [DecidableEq F] in
theorem vertices_le {make : Packet.Make n r N F} (thin : Prune.Sparse s Z t j ps make)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j ps H prev) :
    let f := frame s Z t j H prev
    let gs := Prune.batch s Z t j make H prev f
    (gs.map Packet.size).sum ≤ 2*f.records.length + limit s Z t j H := by
  intro f gs
  let l := limit s Z t j H
  let z := Bands.prepare f l
  let p := fun i => make H prev f (i+1)
  have b : (∑ i ∈ range l, (p i).size) ≤
      ∑ i ∈ range l, ((z.get i).positions.length + 1) :=
    sum_le_sum fun i m => (thin H cut prev valid i (mem_range.mp m)).1
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one] at b
  change (((List.range l).map p).map Packet.size).sum ≤ _
  rw [List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  exact b.trans (Nat.add_le_add_right (Bands.volume f l).1 _)

theorem graphs_le (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (H : Wall n r N)
    (D : Bank n r N F) (l : ℕ) (f : Ticket n r N → Records.Pair n r N F)
    (gs : List (Graph n r N F)) :
    let ws := gs.map fun g => g.display f
    ((gs.map (fun g => g.solve D l)).map Prod.snd).sum ≤
      50000*(ws.length + 3*(ws.map fun g => g.edges.length).sum +
        5*(ws.map Packet.size).sum + 7*(ws.map fun g => Bands.weight g.col).sum) +
        5000*((1+l)*(ws.map Packet.size).sum) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have b := g.price j s Z t H f D l
    simp only [List.map_cons,List.sum_cons,List.length_cons,Graph.display,Nat.mul_add] at ih ⊢
    omega

set_option maxRecDepth 4000 in
private theorem prices {l m e a b z : ℕ}
    (main : z ≤ 50000*(l+a)+5000*((1+l)*b)) (first : a ≤ 40*m+14*e+27*l)
    (second : b ≤ 2*m+l) (small : l ≤ 2*j) :
    z ≤ 4000000*((j+1)*(m+l)+e) := by
  have up := Nat.mul_le_mul (show 1+l ≤ 2*(j+1) by omega) second
  refine main.trans ((Nat.add_le_add (Nat.mul_le_mul_left 50000 (Nat.add_le_add_left first _))
    (Nat.mul_le_mul_left 5000 up)).trans ?_)
  ring_nf
  omega

namespace Here
variable {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here h t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem low_limit : limit s Z t j (B.atlas.set p) ≤ 2*j := by
  have c := logged_tick_lt h good big hit w.cut
  have u := limit_clock w.contacts good big hit w.cut
  omega

theorem solving :
    let l := (B.info p).room
    let f := frame s Z t j (B.atlas.set p) prev
    ((((serve B D p).1.map (fun g => g.solve D l))).map Prod.snd).sum ≤
      4000000*((j+1)*(f.records.length+l)+(f.pairs.length+f.spokes.length+f.links.length)) := by
  intro l f
  let a := (explain s Z t j (B.atlas.set p) prev B.atlas D)
  have b := graphs_le s Z t j (B.atlas.set p) D l a (serve B D p).1
  have d := w.served_eq h good big hit
  dsimp only [a] at b
  rw [d] at b
  have len := congrArg List.length d
  rw [List.length_map,w.length h good big hit] at len
  rw [← len] at b
  have lt : l = limit s Z t j (B.atlas.set p) := w.room
  rw [lt] at b ⊢
  refine prices ?_ (Prune.batch_le Join.foldSweep_sparse w.cut w.ready)
    (vertices_le Join.foldSweep_sparse w.cut w.ready) (w.low_limit h good big hit)
  exact b.trans (le_of_eq (by simp only [Nat.add_assoc]))

end Here
end UMP.UnitWall
