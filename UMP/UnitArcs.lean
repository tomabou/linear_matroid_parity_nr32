import UMP.UnitLink

/-!
# A stream of oriented numerical descriptors

The stream consists of cross contacts, spokes and private links in
that order. A descriptor has two scalar names. No rectangle of repeated
entrances has to be stored.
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
open Shell.Border Stream
inductive Wire (n r N : ℕ) where
  | cross (e : Tag n r N × Tag n r N)
  | spoke (z : Tag n r N)
  | link (e : Link n r N)

abbrev Arc (n r N : ℕ) := Wire n r N × Bool

def wires (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) :=
  (cross B D p).map Wire.cross ++ (spokes B D p).map Wire.spoke ++ (links B D p).map Wire.link

def arcs (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) :=
  (wires B D p).flatMap fun e => [(e,false),(e,true)]

def points : Wire n r N → Tag n r N × Tag n r N
  | .cross e => e
  | .spoke z => (.helper,z)
  | .link e => (sender e.1,e.2)

def ends (e : Arc n r N) := if e.2 then (points e.1).swap else points e.1

def alt (B : Catalog n r N F) : Matrix (Axis n r N) (Axis n r N) F :=
  Cuts.alt (Matrix.of B.entry)

def scalar (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) : Wire n r N → F
  | .cross e => Tiny.product (alt B) (column B D p e.1) (column B D p e.2)
  | .spoke z => if gated B p z then 0 else
      Tiny.product (alt B) (column B D p .helper) (column B D p z)
  | .link _ => -1

def value (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) (e : Arc n r N) :=
  if e.2 then -scalar B D p e.1 else scalar B D p e.1

section

def contact (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F) (j : ℕ)
    (prev : Cache n r N F) (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) : Wire n r N → Bands.Contact n r N F
  | .cross (x,y) => .cross (address B.atlas D p x) (address B.atlas D p y)
  | .spoke z => .spoke (address B.atlas D p z)
  | .link e =>
    let u := translate s Z t j (B.atlas.set p) prev B.atlas D e
    .link u.1 u.2

def unfoldArc (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F) (j : ℕ)
    (prev : Cache n r N F) (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) (z : Arc n r N) : Bands.Arc n r N F :=
  (contact s Z t j prev B D p z.1,z.2)
end

namespace Here
variable {e : Wire n r N} {z : Arc n r N}
variable (w : Here h t j ps B D p prev)
include w

theorem wires_eq :
    (wires B D p).map (contact s Z t j prev B D p) =
      Bands.contacts (Stream.frame s Z t j (B.atlas.set p) prev) := by
  simp only [wires,Bands.contacts,Stream.frame,← w.cross_eq,← w.spokes_eq,← w.links_eq,
    List.map_append,List.map_map]
  rfl

theorem arcs_eq :
    (arcs B D p).map (unfoldArc s Z t j prev B D p) =
      Bands.arcs (Stream.frame s Z t j (B.atlas.set p) prev) := by
  rw [arcs,Bands.arcs,← w.wires_eq,List.flatMap_map,List.map_flatMap]
  rfl

theorem ports (m : e ∈ wires B D p) :
    let r := denotes s Z t j (B.atlas.set p) prev B.atlas D
    let f := Stream.frame s Z t j (B.atlas.set p) prev
    Present B D p s Z t j prev (points e).1 ∧
    Present B D p s Z t j prev (points e).2 ∧
    Prod.map r r (points e) = Bands.ports f (contact s Z t j prev B D p e) := by
  intro r f
  simp only [wires,List.mem_append,List.mem_map] at m
  rcases m with (⟨⟨u,v⟩,h,rfl⟩|⟨a,h,rfl⟩)|⟨⟨a,b⟩,h,rfl⟩
  · obtain ⟨⟨u1,u2⟩,v1,v2⟩ := w.crossings h
    exact ⟨u1,v1,Prod.ext u2 v2⟩
  · obtain ⟨u1,u2⟩ := w.spoke h
    exact ⟨helper_present,u1,Prod.ext rfl u2⟩
  · obtain ⟨u1,v1,v2⟩ := w.ends_link h
    cases a <;> exact ⟨u1,v1,Prod.ext v2 rfl⟩

theorem wire_value (m : e ∈ wires B D p) :
    let H := B.atlas.set p
    scalar B D p e = Join.coefficient (lookupTip s Z t j H) (Matrix.of (tightTable s Z t j ps))
      (Stream.frame s Z t j H prev) (contact s Z t j prev B D p e) := by
  intro H
  have c := w.coeff (z := .helper) trivial
  simp only [wires,List.mem_append,List.mem_map] at m
  rcases m with (⟨⟨u,v⟩,h,rfl⟩|⟨a,h,rfl⟩)|⟨_,_,rfl⟩
  · obtain ⟨⟨u1,u2⟩,v1,v2⟩ := w.crossings h
    rw [scalar,Tiny.product_eq,alt,w.fits.tight,w.coeff u1.1,w.coeff v1.1,u2,v2]
    rfl
  · obtain ⟨u1,u2⟩ := w.spoke h
    rw [scalar,Tiny.product_eq,alt,w.fits.tight,w.gate u1.1,c,w.coeff u1.1,u2]
    rfl
  · rfl

omit [Field F] w in
theorem source (m : z ∈ arcs B D p) : z.1 ∈ wires B D p := by
  obtain ⟨e,a,b⟩ := List.mem_flatMap.mp m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at b
  rcases b with rfl|rfl <;> exact a

theorem arc_spec (m : z ∈ arcs B D p) :
    let H := B.atlas.set p
    let r := denotes s Z t j H prev B.atlas D
    let f := Stream.frame s Z t j H prev
    let u := unfoldArc s Z t j prev B D p z
    Present B D p s Z t j prev (ends z).1 ∧
    Present B D p s Z t j prev (ends z).2 ∧
    Prod.map r r (ends z) = Bands.endpoints f u ∧
    value B D p z = Join.arcValue (lookupTip s Z t j H) (Matrix.of (tightTable s Z t j ps)) f u := by
  intro H r f u
  obtain ⟨a,b,c⟩ := w.ports (source m)
  have d := w.wire_value (source m)
  dsimp only [u,H,r,f,ends,unfoldArc,Bands.endpoints,value,Join.arcValue]
  rw [d,← c]
  split
  · exact ⟨b,a,rfl,rfl⟩
  exact ⟨a,b,rfl,rfl⟩

end Here
end UMP.UnitWall
