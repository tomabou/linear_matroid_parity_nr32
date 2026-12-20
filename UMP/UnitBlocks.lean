import UMP.UnitBitLists
import UMP.UnitBank

/-!
# Physical root blocks

The maximal slots followed by uncovered pairs are sorted by a single
bounded integer. The maximal sets are mutually disjoint, so just the
first physical vertex of each determines their lexicographic order.
-/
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

abbrev Block (n r N : ℕ) := ID n r N ⊕ Fin n

def taken (B : Catalog n r N F) :=
  bitmap (B.top.flatMap B.atlas.pairs)

def unsorted (B : Catalog n r N F) : List (Block n r N) :=
  let mask := taken B
  B.top.map Sum.inl ++ ((List.finRange n).filter fun i => !(mask i)).map Sum.inr

def keyOf (B : Catalog n r N F) : Block n r N → ℕ
  | .inl p => (B.info p).least
  | .inr e => width n r N + e.val

def groups (B : Catalog n r N F) :=
  (UnitRadix.desc (width n r N + n) (keyOf B) (unsorted B)).reverse

structure Placed (h : Completed A s Z) (t : State (Node n r N) F) (j : ℕ)
    (ps : List (Pivot (Node n r N))) (B : Catalog n r N F) : Prop where
  fit : UnitWall.Fits B s Z t j ps
  c : Contacts h t j ps

namespace Placed
variable (w : Placed h t j ps B)
include w

theorem mem_top : p ∈ B.top ↔ p ∈ B.atlas.ring ∧ B.atlas.set p ∈ maxima s Z t j := by
  rw [w.fit.top,Atlas.maximal,List.mem_filter,w.fit.sound.scheduled,Option.isNone_iff_eq_none]
  exact and_congr_right fun m => w.fit.sound.highest w.c m

theorem exists_top (u : ↥(maxima s Z t j)) : ∃ p ∈ B.top, B.atlas.set p = u.val := by
  obtain ⟨p,m,e⟩ := w.fit.sound.covers (s := s) (Z := Z) (H := u.val) (mem_filter.mp u.property).1
  exact ⟨p,w.mem_top.mpr ⟨m,e.symm ▸ u.property⟩,e⟩

noncomputable def handle (u : ↥(maxima s Z t j)) : ID n r N :=
  (w.exists_top u).choose

theorem top (u : ↥(maxima s Z t j)) :
    w.handle u ∈ B.top ∧ B.atlas.set (w.handle u) = u.val := (w.exists_top u).choose_spec

theorem known (u : ↥(maxima s Z t j)) : w.handle u ∈ B.atlas.ring :=
  (w.mem_top.mp (w.top u).1).1

noncomputable def name : ShellGroup s Z t j → Block n r N
  | .inl u => .inl (w.handle u)
  | .inr e => .inr e.val

theorem handle_inj : Function.Injective w.handle := by
  intro u v e
  exact Subtype.ext ((w.top u).2.symm.trans ((congrArg B.atlas.set e).trans (w.top v).2))

theorem inj : Function.Injective w.name := by
  rintro (u|i) (v|k) e
  · exact congrArg Sum.inl (w.handle_inj (Sum.inl.inj e))
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj e))

theorem spare (e : Fin n) :
    taken B e = false ↔ ∀ i : ↥(maxima s Z t j), Sum.inl (e,false) ∉ i.val := by
  simp only [taken,bitmap_eq,mark_eq,decide_eq_false_iff_not,List.mem_flatMap]
  have support (p) (_m : p ∈ B.top) :
      e ∈ B.atlas.pairs p ↔ Sum.inl (e,false) ∈ B.atlas.set p := Atlas.in_pairs e
  constructor
  · intro a i h
    have m := (w.top i).1
    exact a ⟨_,m,(support _ m).mpr (by rw [(w.top i).2]; exact h)⟩
  · rintro a ⟨p,m,h⟩
    exact a ⟨_,(w.mem_top.mp m).2⟩ ((support _ m).mp h)

theorem unsorted_spec (z : Block n r N) :
    z ∈ unsorted B ↔ ∃ i, w.name i = z := by
  rcases z with p|e
  · simp only [unsorted,List.mem_append,List.mem_map,Sum.inl.injEq,
      reduceCtorEq,and_false,exists_false,or_false,exists_eq_right]
    constructor
    · intro m
      let u : ↥(maxima s Z t j) := ⟨_,(w.mem_top.mp m).2⟩
      exact ⟨.inl u,congrArg Sum.inl (w.fit.sound.inj (w.known u) (w.mem_top.mp m).1
        (w.top u).2)⟩
    · rintro (⟨i|i,e⟩)
      · exact Sum.inl.inj e ▸ (w.top i).1
      contradiction
  · simp only [unsorted,List.mem_append,List.mem_map,Sum.inr.injEq,reduceCtorEq,
      and_false,exists_false,false_or,exists_eq_right,List.mem_filter,List.mem_finRange,
      Bool.not_eq_true',true_and,w.spare]
    constructor
    · exact fun m => ⟨.inr ⟨e,m⟩,rfl⟩
    rintro ⟨i|i,h⟩
    · contradiction
    have eq : i.val = e := Sum.inr.inj h
    subst e
    exact i.property

end Placed
end UMP.UnitRoot
