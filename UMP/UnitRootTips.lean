import UMP.UnitTokenMap
import UMP.UnitRootItem
import UMP.UnitSearchDecode

/-! # Decode the last entrance in each selected group

The working bitmap is indexed by a block name and a small stage.
Neither repeated entrances nor interior empty rows require a search.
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
open Stream.Bands
variable {z : Token n r N}
open scoped symmDiff

def pos (z : Token n r N) := (z.1,z.2.1)

def lastOnly (xs : List (Token n r N)) :=
  let seen := Flags.flags (xs.map pos)
  xs.filter fun p => !seen (p.1,p.2.1+1)

def collect (B : Catalog n r N F) (D : Bank n r N F) (xs : List (Token n r N)) :=
  (lastOnly xs).flatMap fun z => (answer B D z).1

def toggle (s : UMP.Selection n) (l : List (Fin n)) :=
  let before := bits s
  let now := bitmap l
  emitSet fun i => before i != now i

theorem flat_bound {X Y : Type} (l : List X) (f : X → List Y) (m : ℕ)
    (le : ∀ x ∈ l, (f x).length ≤ m) : (l.flatMap f).length ≤ m*l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    specialize ih (fun y a => le y (List.mem_cons_of_mem _ a))
    have := le x List.mem_cons_self
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

namespace Linked
variable (v : Linked h t j ps B D o)
include v

def Related (xs : List (Token n r N)) (S : Finset (Item o)) :=
  ∀ z, z ∈ xs ↔ ∃ p ∈ S, v.encode p = z

variable {xs : List (Token n r N)} {S : Finset (Item o)}

theorem found (rel : v.Related xs S) (p : Item o) :
    ((v.name p.1,offset p + 1) ∈ xs.map pos) ↔
      ∃ q ∈ S, p.1 = q.1 ∧ offset p + 1 = offset q := by
  rw [List.mem_map]
  constructor
  · rintro ⟨z,m,e⟩
    obtain ⟨q,ms,rfl⟩ := (rel z).mp m
    exact ⟨q,ms,v.inj (Prod.mk.inj e).1.symm,(Prod.mk.inj e).2.symm⟩
  rintro ⟨q,m,k,l⟩
  exact ⟨_,(rel _).mpr ⟨q,m,rfl⟩,Prod.ext (congrArg v.name k.symm) l.symm⟩

theorem last_mem (rel : v.Related xs S) (p : Item o) :
    v.encode p ∈ lastOnly xs ↔ p ∈ S ∧
      ¬∃ q ∈ S, p.1 = q.1 ∧ offset p + 1 = offset q := by
  rw [lastOnly,Flags.flags_eq,List.mem_filter,mark_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  exact and_congr ((rel _).trans (by simp [v.encode_inj.eq_iff])) (not_congr (v.found rel p))

theorem at_tip (rel : v.Related xs S) (e : Fin n) :
    e ∈ collect B D xs ↔ e ∈ tips S := by
  rw [collect,List.mem_flatMap,tips,mem_biUnion]
  have mem (p : Item o) :
      e ∈ (answer B D (v.encode p)).1 ↔ e ∈ Layout.support p := by
    rw [← v.support_eq,members,List.mem_toFinset]
  constructor
  · rintro ⟨z,m,g⟩
    obtain ⟨p,_,rfl⟩ := (rel z).mp (List.mem_of_mem_filter m)
    obtain ⟨a,b⟩ := (v.last_mem rel p).mp m
    exact ⟨p,a,by rw [ite_eq_right b]; exact (mem p).mp g⟩
  rintro ⟨p,a,m⟩
  split at m
  · contradiction
  exact ⟨_,(v.last_mem rel p).mpr ⟨a,by assumption⟩,(mem p).mpr m⟩

theorem toggle_eq (rel : v.Related xs S) : toggle s (collect B D xs) = s ∆ tips S := by
  ext e
  simp only [toggle,emit_mem,bitmap_eq,mark_eq,bits,UnitSearch.side_eq,Finset.mem_symmDiff,v.at_tip rel]
  by_cases a : e ∈ s <;> by_cases b : e ∈ tips S <;> simp [a,b]

theorem collect_bound (rel : v.Related xs S) :
    (collect B D xs).length ≤ (2*j+1)*xs.length := by
  refine (flat_bound _ _ (2*j+1) ?_).trans (Nat.mul_le_mul_left _ (List.length_filter_le _ _))
  intro z m
  obtain ⟨p,_,rfl⟩ := (rel z).mp (List.mem_of_mem_filter m)
  refine (v.value_eq p).2.trans (p.2.1.isLt.trans_le (ceiling_le _ _)) |>.trans ?_
  exact (min_le_right _ _).trans (Nat.sub_le _ _)

end Linked
end UMP.UnitRoot
