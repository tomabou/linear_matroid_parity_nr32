import UMP.UnitTiny
import UMP.UnitCatalogCost
import UMP.WallFiberFinal

/-!
# Numbering the outputs of one length

An offset into a saved row gives both the support list and the two
coefficients. A gap has no offset. A zero length request uses the same
truncated predecessor as the reference implementation.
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

abbrev Axis (n r N : ℕ) := Node n r N ⊕ Node n r N
abbrev Ray (n r N : ℕ) (F : Type) := Tiny (Axis n r N) F
abbrev Answer (n r N : ℕ) (F : Type) := List (Fin n) × Ray n r N F
abbrev Row (n r N : ℕ) (F : Type) := Array (Answer n r N F)
abbrev Bank (n r N : ℕ) (F : Type) := ID n r N → ℕ → Row n r N F

def members (e : Answer n r N F) := e.1.toFinset

def choiceAt (v : Row n r N F) (i : ℕ) : Answer n r N F :=
  v[i]?.getD ([], Tiny.zero)

structure Agrees [Field F] (v : Row n r N F) (e : Entry n r N F) : Prop where
  names : v.toList.map members = e.ids
  distinct : e.ids.Nodup
  field : ∀ z ∈ v.toList, z.2.value = e.read (members z)
  support : ∀ z ∈ v.toList, z.1.Nodup

def Aligned [Field F] (a : Atlas (Node n r N)) (D : Bank n r N F) (prev : Cache n r N F) :=
  ∀ q ∈ a.ring, ∀ i, Agrees (D q i) (prev (a.set q) i)

variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}

namespace Agrees
variable {v : Row n r N F} {e : Entry n r N F} (w : Agrees v e)
include w

theorem size : v.size = e.ids.length := by rw [← w.names,List.length_map,Array.length_toList]

theorem item (hi : i < v.size) :
    choiceAt v i ∈ v.toList ∧ members (choiceAt v i) = e.ids[i]'(w.size ▸ hi) := by
  have hi' : i < v.toList.length := by simpa
  have eq : choiceAt v i = v.toList[i] := by
    simp [choiceAt,Array.getElem?_eq_getElem hi]
  rw [eq]
  exact ⟨List.getElem_mem _,by simp [← w.names]⟩

theorem get (hi : i < v.size) :
    (choiceAt v i).2.value = e.read (members (choiceAt v i)) :=
  w.field _ (w.item hi).1

theorem unique (hi : i < v.size) : e.ids.idxOf (members (choiceAt v i)) = i := by
  rw [(w.item hi).2,w.distinct.idxOf_getElem]

theorem all :
    (List.range v.size).map (fun i => members (choiceAt v i)) = e.ids := by
  apply List.ext_getElem
  · simp [w.size]
  intro i hi _
  simp only [List.length_map,List.length_range] at hi
  rw [List.getElem_map,List.getElem_range]
  exact (w.item hi).2

theorem empty : v.size = 0 ↔ e.ids = [] := by simp [w.size]

end Agrees

def height (v : ℕ → Row n r N F) : ℕ → ℕ
  | 0 => 0
  | i+1 => if (v (i+1)).size = 0 then height v i else i+1

omit [Field F] in
theorem height_spec (v : ℕ → Row n r N F) (l : ℕ) :
    height v l ≤ l ∧ (0 < height v l → (v (height v l)).size ≠ 0) ∧
    ∀ i, 0 < i → i ≤ l → (v i).size ≠ 0 → i ≤ height v l := by
  induction l with
  | zero => simp [height]; grind
  | succ i ih =>
    rw [height]
    split
    · next z =>
      refine ⟨by omega,ih.2.1,fun k hk le nz => ih.2.2 k hk ?_ nz⟩
      have : k ≠ i+1 := by rintro rfl; contradiction
      omega
    · next z => exact ⟨le_rfl,fun _ => z,fun _ _ le _ => le⟩

def highest (B : Catalog n r N F) (D : Bank n r N F) (q : ID n r N) :=
  height (D q) (B.info q).cap

theorem highest_eq (w : Fits B s Z t j ps) (d : Aligned B.atlas D prev) (m : q ∈ B.atlas.ring) :
    highest B D q = Records.last (B.atlas.set q) (prev (B.atlas.set q)) := by
  have cap := (w.info _ m).2.2.2.2.1
  rw [highest,cap]
  obtain ⟨le,nz,up⟩ := height_spec (D q) (capacity (B.atlas.set q))
  apply Nat.le_antisymm
  · rcases Nat.eq_zero_or_pos (height (D q) (capacity (B.atlas.set q))) with z|pos
    · rw [z]; exact Nat.zero_le _
    exact Records.le_last pos le (mt (d q m _).empty.mpr (nz pos))
  rcases Nat.eq_zero_or_pos (Records.last (B.atlas.set q) (prev (B.atlas.set q))) with z|pos
  · rw [z]; exact Nat.zero_le _
  exact up _ pos (Records.last_le _ _) (mt (d q m _).empty.mp (Records.last_nonempty pos))

end UMP.UnitWall
