import UMP.UnitBlockOrder
import UMP.UnitTag

/-! # Addressing the rows at the root including singleton groups -/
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

def anchor (B : Catalog n r N F) : Block n r N → Node n r N
  | .inl p => (B.info p).bud
  | .inr e => .inl (e,false)

def origin (B : Catalog n r N F) (j : ℕ) (g : Block n r N) :=
  2*j+1 - (B.level (anchor B g)).toNat

def side (B : Catalog n r N F) (g : Block n r N) :=
  1 - (B.base (anchor B g)).toNat

def cutoffAt (B : Catalog n r N F) (j : ℕ) (g : Block n r N) :=
  let m := match g with
    | .inl p => (B.info p).cap
    | .inr _ => 1
  min m (2*j+1 - origin B j g)

def row (B : Catalog n r N F) (D : Bank n r N F) : Block n r N → ℕ → Row n r N F
  | .inl p => D p
  | .inr e => fun _ => #[([e],basis B (.inl (e,true)))]

def extentAt (B : Catalog n r N F) (D : Bank n r N F) (j : ℕ) (g : Block n r N) :=
  height (row B D g) (cutoffAt B j g)

def countAt (B : Catalog n r N F) (D : Bank n r N F) (g : Block n r N) (d : ℕ) :=
  max 1 (row B D g (d+1)).size

namespace Placed
variable (w : Placed h t j ps B)
include w

theorem anchor_eq (g : ShellGroup s Z t j) :
    anchor B (w.name g) = lookupBud s Z t j g := by
  rcases g with u|e
  · rw [name,anchor,(w.fit.info _ (w.known u)).2.1,(w.top u).2]
    rfl
  · rfl

theorem origin_eq (g : ShellGroup s Z t j) :
    origin B j (w.name g) = (readPorts s Z t j).start g := by
  rw [origin,w.anchor_eq,w.fit.level]
  rfl

theorem side_eq (g : ShellGroup s Z t j) :
    side B (w.name g) = tipBit s Z t j g := by
  rw [side,w.anchor_eq,w.fit.base,lookupBud_eq w.c,bud_side]
  have := tipBit_le g
  omega

theorem cutoff_eq (g : ShellGroup s Z t j) :
    cutoffAt B j (w.name g) = readCutoff s Z t j g := by
  unfold cutoffAt readCutoff
  rw [w.origin_eq]
  rcases g with u|e
  · simp only [name,(w.fit.info _ (w.known u)).2.2.2.2.1,(w.top u).2]
    rfl
  · simp [name,readBlock]

theorem basis_eq (x : Node n r N) :
    (basis B x).value = Pi.single (tagged s Z x) 1 := by
  rw [basis,Tiny.value_one,w.fit.base]
  rfl

end Placed

structure Linked (h : Completed A s Z) (t : State (Node n r N) F) (j : ℕ)
    (ps : List (Pivot (Node n r N))) (B : Catalog n r N F) (D : Bank n r N F)
    (o : WallOutput s Z t j) : Prop extends Placed h t j ps B where
  valid : o.Local ps
  rows : ∀ u k, Agrees (D (toPlaced.handle u) k) (o u k)

abbrev menus (o : WallOutput s Z t j) := o.lists (readCutoff s Z t j)
abbrev Item (o : WallOutput s Z t j) := Index (ceiling (menus o)) (staged (menus o))

namespace Linked
variable (v : Linked h t j ps B D o)
include v

theorem menu (g : ShellGroup s Z t j) {k : ℕ} (lo : 0 < k)
    (hi : k ≤ readCutoff s Z t j g) :
    (row B D (v.name g) k).toList.map members = staged (menus o) g k := by
  cases k with
  | zero => omega
  | succ d =>
    rw [show staged (menus o) g (d+1) = menus o g ⟨d,hi⟩ from staged_succ _ _ ⟨d,hi⟩]
    rcases g with u|e
    · exact (v.rows u (d+1)).names
    · simp [row,Placed.name,menus,WallOutput.lists,members]

theorem occupied (g : ShellGroup s Z t j) {k : ℕ} (lo : 0 < k)
    (hi : k ≤ readCutoff s Z t j g) :
    (row B D (v.name g) k).size ≠ 0 ↔ ∃ R, R ∈ staged (menus o) g k := by
  rw [← v.menu g lo hi,← List.length_pos_iff_exists_mem]
  simp [Nat.pos_iff_ne_zero]

theorem extent_eq (g : ShellGroup s Z t j) :
    extentAt B D j (v.name g) = ceiling (menus o) g := by
  rw [extentAt,v.cutoff_eq]
  let k := height (row B D (v.name g)) (readCutoff s Z t j g)
  obtain ⟨le,nz,up⟩ := height_spec (row B D (v.name g)) (readCutoff s Z t j g)
  apply Nat.le_antisymm
  · rcases Nat.eq_zero_or_pos k with z|pos
    · exact z.le.trans (Nat.zero_le _)
    obtain ⟨R,m⟩ := (v.occupied g pos le).mp (nz pos)
    exact (staged_bounds _ m).2
  rcases Nat.eq_zero_or_pos (ceiling (menus o) g) with z|pos
  · exact z.le.trans (Nat.zero_le _)
  have cap := ceiling_le (menus o) g
  exact up _ pos cap ((v.occupied g pos cap).mpr (ceiling_last _ _ pos))

theorem count_eq (g : ShellGroup s Z t j) (d : Fin (ceiling (menus o) g)) :
    countAt B D (v.name g) d.val =
      (entries (staged (menus o) g (d.val+1))).length := by
  rw [countAt,entries_length,← v.menu g (Nat.succ_pos _) (d.isLt.trans_le (ceiling_le _ g))]
  simp

end Linked
end UMP.UnitRoot
