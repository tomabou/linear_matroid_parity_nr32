import UMP.UnitPlace

/-!
# Streaming the two sides

The growing lists are strict arguments. At each owner only the new block
is prepended to them. An empty second factor is checked before traversing
a rectangle. Thus the traversal charges one visit per owner and position
and a constant number of visits per emitted pair.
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

section
variable {U V K L : Type}

def sweep (f : U → Bool → List K) : List K → List K → List U → List (K × K)
  | _,_,[] => []
  | x,y,e::l =>
    let a := f e true
    let b := f e false
    Stream.tile a y ++ (Stream.tile x b ++ sweep f (a ++ x) (b ++ y) l)

theorem sweep_eq (f : U → Bool → List K) (x y : List K) (l : List U) :
    sweep f x y l = Stream.sweep f (fun b => if b then x else y) l := by
  induction l generalizing x y with
  | nil => rfl
  | cons e l ih =>
    rw [sweep,Stream.sweep,ih]
    have eq : Stream.join (fun b => if b then x else y) (f e) =
        fun b => if b then f e true ++ x else f e false ++ y := by
      funext b; cases b <;> rfl
    rw [eq]; rfl

theorem map_tile (g : K → L) (x y : List K) :
    (Stream.tile x y).map (Prod.map g g) = Stream.tile (x.map g) (y.map g) := by
  cases y with
  | nil => rfl
  | cons a y =>
    let l := a :: y
    change (x.flatMap (fun i => l.map (Prod.mk i))).map (Prod.map g g) =
      (x.map g).flatMap (fun i => (l.map g).map (Prod.mk i))
    rw [List.map_flatMap,List.flatMap_map]
    simp only [List.map_map,Function.comp_def,Prod.map_apply]

theorem mapped_sweep (f : U → Bool → List K) (g : K → L) (p : V → Bool → List L)
    (d : U → V) (l : List U) (e : ∀ i ∈ l, ∀ b, (f i b).map g = p (d i) b)
    (v : Bool → List K) :
    (Stream.sweep f v l).map (Prod.map g g) =
      Stream.sweep p (fun b => (v b).map g) (l.map d) := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    have eq : (fun b => (Stream.join v (f i) b).map g) =
        Stream.join (fun b => (v b).map g) (p (d i)) := by
      funext b; simp only [Stream.join,List.map_append,e i List.mem_cons_self]
    simp only [List.map_cons,Stream.sweep,List.map_append,map_tile,e i List.mem_cons_self,
      ih (fun j m => e j (List.mem_cons_of_mem _ m)),eq]
end

def cross (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) :=
  sweep (side B D) [] [] (owners B p)

def spokes (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) :=
  let b := !(B.base (B.info p).tip)
  ((owners B p).flatMap fun u => side B D u b).filter fun z => !(inherited B p z)

namespace Here
variable {z v : Tag n r N}
variable (w : Here h t j ps B D p prev)
include w

theorem cross_eq :
    let g := address B.atlas D p
    (cross B D p).map (Prod.map g g) = Stream.cells s Z t j (B.atlas.set p) prev := by
  intro g
  have m : cross B D p = Stream.emit (side B D) (owners B p) := by
    rw [cross,sweep_eq]
    simp [Stream.emit]
  rw [m,Stream.cells,← w.owners_eq]
  exact mapped_sweep _ _ _ _ _ (fun _ a => w.side_eq a) (fun _ => [])

theorem crossings (m : (z,v) ∈ cross B D p) :
    (Present B D p s Z t j prev z ∧
      denotes s Z t j (B.atlas.set p) prev B.atlas D z =
        Stream.read s Z t j (B.atlas.set p) prev (address B.atlas D p z)) ∧
    (Present B D p s Z t j prev v ∧
      denotes s Z t j (B.atlas.set p) prev B.atlas D v =
        Stream.read s Z t j (B.atlas.set p) prev (address B.atlas D p v)) := by
  have nd : (owners B p).Nodup :=
    List.Nodup.of_map _ (by rw [w.owners_eq]; exact Stream.owners_nd)
  rw [cross,sweep_eq] at m
  simp only [ite_self] at m
  obtain ⟨_,a,_,b,_,u,y⟩ := (Stream.mem_emit nd).mp m
  exact ⟨w.placed a u,w.placed b y⟩

theorem spoke (m : z ∈ spokes B D p) :
    Present B D p s Z t j prev z ∧
      denotes s Z t j (B.atlas.set p) prev B.atlas D z =
        Stream.read s Z t j (B.atlas.set p) prev (address B.atlas D p z) := by
  obtain ⟨_,mo,mz⟩ := List.mem_flatMap.mp (List.mem_filter.mp m).1
  exact w.placed mo mz

theorem spokes_eq :
    (spokes B D p).map (address B.atlas D p) =
      Stream.spokes s Z t j (B.atlas.set p) prev := by
  let b := !(B.base (B.info p).tip)
  have e : b = Stream.anchorSide s Z t j (B.atlas.set p) := by
    simp only [b,w.fits.base,w.tip,Stream.anchorSide]
  have a : ((owners B p).flatMap fun u => side B D u b).map (address B.atlas D p) =
      (Stream.owners s Z t j (B.atlas.set p)).flatMap fun u => Stream.positions s Z t j prev u b := by
    rw [← w.owners_eq,List.map_flatMap,List.flatMap_map]
    exact List.flatMap_congr (fun _ m => w.side_eq m b)
  rw [spokes,Stream.spokes,← e,← a,List.filter_map]
  apply congrArg
  apply List.filter_congr
  intro x mx
  obtain ⟨_,mo,mz⟩ := List.mem_flatMap.mp mx
  obtain ⟨pm,eq⟩ := w.placed mo mz
  simp [w.inherit_flag pm.1,eq]

end Here
end UMP.UnitWall
