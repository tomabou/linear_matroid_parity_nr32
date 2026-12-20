import UMP.UnitRootBook

/-! # The numbering equivalences, including adjacent central queries -/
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

namespace Linked
variable (v : Linked h t j ps B D o)
include v

noncomputable def display : (i : ℕ) → Levels o i → EntryAt n r N i
  | 0, z => z.val
  | l+1, z => v.labelEnd l z

theorem labels_inj (l : ℕ) : Function.Injective (v.labelEnd l) := by
  intro a b eq
  obtain ⟨m,n⟩ := Prod.mk.inj eq
  exact Prod.ext (Subtype.ext (v.encode_inj m)) (Subtype.ext n)

theorem book_eq (l : ℕ) :
    (book B D j Z l).toList = (ordering o l).map (v.display l) := by
  cases l with
  | zero =>
    rw [book_zero,sources_eq]
    rfl
  | succ l =>
    rw [book_succ]
    exact v.listed l

theorem numbered (l : ℕ) :
    ∃ e : Number (book B D j Z) l ≃ Levels o l,
      (enumerate (book B D j Z) l).map e = ordering o l ∧
      ∀ i, fetch (book B D j Z) l i = v.display l (e i) :=
  numbering (v.book_eq l) (ordering_spec o l).1 (ordering_spec o l).2

noncomputable def equiv (l : ℕ) := (v.numbered l).choose

theorem enumerated (l : ℕ) :
    (enumerate (book B D j Z) l).map (v.equiv l) = ordering o l := (v.numbered l).choose_spec.1

theorem index_eq (l : ℕ) (i : Number (book B D j Z) l) :
    fetch (book B D j Z) l i = v.display l (v.equiv l i) := (v.numbered l).choose_spec.2 i

theorem queried :
    (queries (book B D j Z) j).map (UnitBand.twice (v.equiv (j+1))) = central o := by
  let f := fun p : Levels o (j+1) × Levels o (j+1) => (v.labelEnd j p.1,v.labelEnd j p.2)
  have hf : Function.Injective f := by
    intro a b eq
    obtain ⟨x,y⟩ := Prod.mk.inj eq
    exact Prod.ext (v.labels_inj _ x) (v.labels_inj _ y)
  apply List.map_injective_iff.mpr hf
  unfold queries UnitBand.twice f
  rw [adjacent_map,v.enumerated,adjacent_map,← v.listed,endsAt,adjacent_spread]
  exact v.central_eq

end Linked
end UMP.UnitRoot
