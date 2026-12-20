import UMP.UnitRootOrder

/-! # The numbered rows agree with both semantic enumerations -/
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

def sources (Z : Finset (Fin r)) := (List.finRange r).filter (UnitSearch.bits Z)

theorem sources_eq (Z : Finset (Fin r)) :
    sources Z = (Z.attach.sort (· ≤ ·)).map Subtype.val := by
  have eq : Z.attach = univ := Finset.ext (fun i => by simp)
  rw [eq]
  apply ordered_enum (key := id)
  · exact fun {_ _} h => h
  · exact ((List.pairwise_lt_finRange _).filter _).imp fun h => h.le
  · exact (List.nodup_finRange _).filter _
  · simp [sources,UnitSearch.bits,UnitSearch.side_eq]

abbrev End (n r N : ℕ) := Token n r N × Bool

def endsAt (B : Catalog n r N F) (D : Bank n r N F) (j l : ℕ) :=
  spread j l (slice B D j (l+1))

def both {X : Type} (p : X) := ((p,false),(p,true))

theorem lex_strict {I K J : Type} [LinearOrder I] [LinearOrder K] [LinearOrder J]
    {f : I → K} (mx : StrictMono f) {u v : I} {a b : J}
    (le : toLex (u,a) < toLex (v,b)) : toLex (f u,a) < toLex (f v,b) := by
  rcases Prod.Lex.toLex_lt_toLex.mp le with e|⟨e,g⟩
  · exact Prod.Lex.left _ _ (mx e)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨congrArg f e,g⟩)

theorem lex_strict2 {I K J : Type} [LinearOrder I] [LinearOrder K] [LinearOrder J]
    {f : I → K} (mx : StrictMono f) {u v : I} {a b : J} {i l : Bool}
    (le : toLex (toLex (u,a),i) < toLex (toLex (v,b),l)) :
    toLex (toLex (f u,a),i) < toLex (toLex (f v,b),l) := by
  rcases Prod.Lex.toLex_lt_toLex.mp le with e|⟨e,g⟩
  · exact Prod.Lex.left _ _ (lex_strict mx e)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (toLex.injective e)
    exact Prod.Lex.right _ g

namespace Linked
variable (v : Linked h t j ps B D o)
include v

noncomputable def labelEnd (l : ℕ) (p : Levels o (l+1)) : End n r N :=
  (v.encode p.1.val,p.2.val)

theorem listed (l : ℕ) :
    endsAt B D j l = (ordering o (l+1)).map (v.labelEnd l) := by
  let := imposed (groupOrder s Z t j)
  unfold ordering
  rw [band_upper]
  apply orderedBy_eq _ (p := fun z => toLex (priority B z.1,z.2))
  · intro a b e
    exact lex_strict2 (f := keyOf B ∘ v.name) (fun {_ _} d => v.increasing d) e
  · exact spread_order (v.layer_sort (l+1))
  · rintro ⟨z,b⟩
    rw [endsAt,spread_mem,v.layer_mem]
    constructor
    · rintro ⟨⟨p,e⟩,h⟩
      exact ⟨(p,⟨b,h⟩),Prod.ext e rfl⟩
    · rintro ⟨p,e⟩
      cases e
      exact ⟨⟨p.1,rfl⟩,p.2.property⟩

theorem central_eq :
    (slice B D j (j+1)).map both = (central o).map
      (fun q => (v.labelEnd j q.1,v.labelEnd j q.2)) := by
  let := imposed (groupOrder s Z t j)
  have key : slice B D j (j+1) =
      (orderedBy tierKey tierKey_injective).map (fun p : RowsAt o (j+1) => v.encode p.val) := by
    apply orderedBy_eq _ (p := priority B) _ (v.layer_sort _) (v.layer_mem _)
    intro a b e
    exact lex_strict (f := keyOf B ∘ v.name) (fun {_ _} d => v.increasing d) e
  unfold central
  rw [center_eq,key,List.map_map,List.map_map]
  rfl

end Linked
end UMP.UnitRoot
