import UMP.UnitEmit

/-!
# Private links with a single physical receiving name

The inherited link is emitted once. The other senders are precisely
the tickets strictly before the final occupied length, including gaps.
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

abbrev Link (n r N : ℕ) := Option (Ticket n r N) × Tag n r N

def childLinks (B : Catalog n r N F) (D : Bank n r N F) (p q : ID n r N) :
    List (Link n r N) :=
  let L := highest B D q
  let first := if 0 < L ∧ inside B p q then [(none,Tag.enter q 1)] else []
  first ++ ((stairs D q L).filter fun e => e.1 < L).map fun e =>
    (some (.inr (q,e)),.enter q (e.1+1))

def links (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) :=
  (B.children p).flatMap (childLinks B D p)

def sender : Option (Ticket n r N) → Tag n r N
  | none => .helper
  | some z => label z true

def translate (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) (a : Atlas (Node n r N)) (D : Bank n r N F) :=
  Prod.map (Option.map (explain s Z t j H prev a D)) (denotes s Z t j H prev a D)

namespace Here
variable (w : Here h t j ps B D p prev)
include w

theorem link_eq (m : q ∈ B.children p) :
    (childLinks B D p q).map (translate s Z t j (B.atlas.set p) prev B.atlas D) =
      Records.childLinks s Z t j (B.atlas.set p) (B.atlas.set q) (prev (B.atlas.set q)) := by
  have mq := w.known m
  rw [childLinks,List.map_append,Records.childLinks,← stairs_eq w.fits w.rows mq,
    ← highest_eq w.fits w.rows mq,w.within mq]
  simp only [decide_eq_true_eq]
  congr 1
  · split <;> rfl
  rw [List.filter_map,List.map_map,List.map_map]
  rfl

theorem links_eq :
    (links B D p).map (translate s Z t j (B.atlas.set p) prev B.atlas D) =
      Records.links s Z t j (B.atlas.set p) prev := by
  rw [links,List.map_flatMap,Records.links,← w.order,List.flatMap_map]
  exact List.flatMap_congr fun _ m => w.link_eq m

theorem ends_link {z : Link n r N} (m : z ∈ links B D p) :
    Present B D p s Z t j prev (sender z.1) ∧ Present B D p s Z t j prev z.2 ∧
    denotes s Z t j (B.atlas.set p) prev B.atlas D (sender z.1) =
      (z.1.map (explain s Z t j (B.atlas.set p) prev B.atlas D)).elim
        (Records.anchor s Z t j (B.atlas.set p)) Records.Pair.exit := by
  obtain ⟨q,mq,ma⟩ := List.mem_flatMap.mp m
  rw [childLinks,List.mem_append] at ma
  rcases ma with e|a
  · split at e
    · next h =>
      obtain rfl := List.mem_singleton.mp e
      exact ⟨helper_present,w.enter_present mq (by decide) h.1,rfl⟩
    contradiction
  obtain ⟨u,mf,rfl⟩ := List.mem_map.mp a
  obtain ⟨ms,lt⟩ := List.mem_filter.mp mf
  obtain ⟨k,mk,mt⟩ := List.mem_flatMap.mp ms
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mt
  obtain ⟨_,_,ek⟩ := List.mem_range'.mp mk
  have pos : 0 < k := by omega
  have hi : k < highest B D q := of_decide_eq_true lt
  exact ⟨w.exit_present mq pos hi.le mi,w.enter_present mq (Nat.succ_pos _) hi,rfl⟩

end Here
end UMP.UnitWall
