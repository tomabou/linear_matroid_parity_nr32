import UMP.UnitRootItem
import UMP.RootVisitsOrder

/-! # Generating all the record identifiers in increasing order -/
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

def tokens (B : Catalog n r N F) (D : Bank n r N F) (j : ℕ) :=
  (groups B).flatMap fun g =>
    (List.range (extentAt B D j g)).flatMap fun d =>
      (List.range (countAt B D g d)).map fun i => (g,d,i)

def priority (B : Catalog n r N F) (z : Token n r N) :=
  toLex (keyOf B z.1,toLex (z.2.1,z.2.2))

def activeAt (B : Catalog n r N F) (j : ℕ) (z : Token n r N) :=
  decide ((2*j+1 - (origin B j z.1 + z.2.1) +
    (if z.2.1 % 2 = side B z.1 then 1 else 0)) % 2 = 1)

def gradeAt (B : Catalog n r N F) (j : ℕ) (z : Token n r N) :=
  min (2*j+1 - (origin B j z.1 + z.2.1)) (origin B j z.1 + z.2.1 + 1)

def layers (B : Catalog n r N F) (D : Bank n r N F) (j : ℕ) :=
  Buckets.build (gradeAt B j) (j+2) ((tokens B D j).filter (activeAt B j))

def slice (B : Catalog n r N F) (D : Bank n r N F) (j l : ℕ) :=
  (layers B D j)[l]?.getD []

omit [Field F] in
theorem grade_le (B : Catalog n r N F) (j) (z : Token n r N) : gradeAt B j z < j+2 := by
  unfold gradeAt
  omega

theorem slice_spec (B : Catalog n r N F) (D : Bank n r N F) (j l : ℕ) :
    slice B D j l = ((tokens B D j).filter (activeAt B j)).filter
      (fun z => gradeAt B j z == l) := by
  unfold slice layers
  by_cases m : l < j+2
  · exact Buckets.lookup _ _ _ m _
  rw [Array.getElem?_eq_none (by rw [Buckets.size]; omega),Option.getD_none]
  exact (List.filter_eq_nil_iff.mpr (fun z _ => by
    have := grade_le B j z
    simp [show gradeAt B j z ≠ l by omega])).symm

abbrev startOf (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) := (readPorts s Z t j).start
abbrev RowsAt (o : WallOutput s Z t j) :=
  Tier (ceiling (menus o)) (staged (menus o)) (startOf s Z t j) (tipBit s Z t j) j
abbrev Levels (o : WallOutput s Z t j) :=
  Layout.Band (ceiling (menus o)) (staged (menus o)) (startOf s Z t j) (tipBit s Z t j) j Z

theorem ordered_lt (X : Type) [Fintype X] [LinearOrder X] :
    (ordered X).Pairwise (· < ·) := (Finset.sortedLT_sort univ).pairwise

namespace Linked
variable (v : Linked h t j ps B D o)
include v

theorem group_mem (u : Block n r N) : u ∈ groups B ↔ ∃ g, v.name g = u := by
  rw [v.arranged,List.mem_map]
  simp [ordered]

theorem token_mem (z : Token n r N) :
    z ∈ tokens B D j ↔ ∃ p : Item o, v.encode p = z := by
  rcases z with ⟨b,d,i⟩
  simp only [tokens,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨g,mg,l,ml,k,mk,rfl,rfl,rfl⟩
    obtain ⟨a,rfl⟩ := (v.group_mem _).mp mg
    rw [v.extent_eq] at ml
    rw [show countAt B D (v.name a) l = _ from v.count_eq a ⟨l,ml⟩] at mk
    exact ⟨⟨a,⟨l,ml⟩,⟨k,mk⟩⟩,rfl⟩
  · rintro ⟨⟨g,d,i⟩,e⟩
    cases e
    exact ⟨_,(v.group_mem _).mpr ⟨g,rfl⟩,d.val,by rw [v.extent_eq]; exact d.isLt,
      i.val,by rw [v.count_eq]; exact i.isLt,rfl,rfl,rfl⟩

theorem token_order :
    (tokens B D j).Pairwise (fun a b => priority B a < priority B b) := by
  have pg : (groups B).Pairwise (fun a b => keyOf B a < keyOf B b) := by
    let := imposed (groupOrder s Z t j)
    rw [v.arranged,List.pairwise_map]
    exact (ordered_lt (ShellGroup s Z t j)).imp
      (fun e => v.increasing e)
  unfold tokens
  refine List.pairwise_flatMap.mpr ⟨fun g _ => List.pairwise_flatMap.mpr ⟨?_,?_⟩,?_⟩
  · intro d _
    rw [List.pairwise_map]
    exact (List.sortedLT_range _).pairwise.imp fun h =>
      Prod.Lex.right _ (Prod.Lex.right _ h)
  · refine (List.sortedLT_range _).pairwise.imp ?_
    intro d k le x a y b
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp b
    exact Prod.Lex.right _ (Prod.Lex.left _ _ le)
  · refine pg.imp ?_
    intro u w le x a y b
    obtain ⟨_,_,a⟩ := List.mem_flatMap.mp a
    obtain ⟨_,_,b⟩ := List.mem_flatMap.mp b
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
    exact Prod.Lex.left _ _ le

theorem layer_mem (l) (z : Token n r N) :
    z ∈ slice B D j l ↔ ∃ p : RowsAt o l, v.encode p.val = z := by
  rw [slice_spec,List.mem_filter,List.mem_filter,beq_iff_eq,v.token_mem]
  have act (p : Item o) :
      activeAt B j (v.encode p) = true ↔ Live (startOf s Z t j) (tipBit s Z t j) (2*j+1) p := by
    simp only [activeAt,encode,v.origin_eq,v.side_eq,decide_eq_true_iff]
    rfl
  have dep (p : Item o) : gradeAt B j (v.encode p) = Layout.depth (startOf s Z t j) j p := by
    simp only [gradeAt,encode,v.origin_eq]
    rfl
  constructor
  · rintro ⟨⟨⟨p,rfl⟩,a⟩,b⟩
    exact ⟨⟨p,(act p).mp a,(dep p).symm.trans b⟩,rfl⟩
  rintro ⟨p,rfl⟩
  exact ⟨⟨⟨_,rfl⟩,(act _).mpr p.property.1⟩,(dep _).trans p.property.2⟩

theorem layer_sort (l) :
    (slice B D j l).Pairwise (fun a b => priority B a < priority B b) := by
  rw [slice_spec]
  exact (v.token_order.filter _).filter _

end Linked
end UMP.UnitRoot
