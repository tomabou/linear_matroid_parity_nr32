import UMP.UnitRootRows

/-! # Constant-time access to an exterior column and its list pointer -/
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

abbrev Token (n r N : ℕ) := Block n r N × ℕ × ℕ

def answer (B : Catalog n r N F) (D : Bank n r N F) (p : Token n r N) :=
  choiceAt (row B D p.1 (p.2.1+1)) p.2.2

omit [Field F] in
theorem entries_get (u : Row n r N F) {l : List (UMP.Selection n)}
    (em : u.toList.map members = l) (i : Fin (entries l).length) :
    members (choiceAt u i.val) = (entries l).get i := by
  subst l
  rw [List.get_eq_getElem]
  by_cases zero : u.size = 0
  · have e : u = #[] := Array.size_eq_zero_iff.mp zero
    subst u
    have : i.val = 0 := by simpa [entries,Nat.lt_one_iff] using i.isLt
    simp [entries,choiceAt,this,members]
  have pos : u.toList.map members ≠ [] := by simpa [Array.size_eq_zero_iff] using zero
  have hi := i.isLt
  simp only [entries,ite_eq_right pos,List.length_map,Array.length_toList] at hi
  simp [entries,pos,choiceAt,hi]

namespace Linked
variable (v : Linked h t j ps B D o)
include v

noncomputable def encode (p : Item o) : Token n r N := (v.name p.1,p.2.1.val,p.2.2.val)

theorem encode_inj : Function.Injective v.encode := by
  rintro ⟨g,d,i⟩ ⟨g',d',i'⟩ e
  simp only [encode,Prod.mk.injEq,v.inj.eq_iff] at e
  obtain ⟨rfl,q,f⟩ := e
  cases Fin.ext q
  cases Fin.ext f
  rfl

theorem support_eq (p : Item o) :
    members (answer B D (v.encode p)) = Layout.support p :=
  entries_get _ (v.menu p.1 (Nat.succ_pos _)
    (p.2.1.isLt.trans_le (ceiling_le _ _))) p.2.2

theorem row_item (g : ShellGroup s Z t j) {k : ℕ} (lo : 0 < k)
    (hi : k ≤ readCutoff s Z t j g) {z : Answer n r N F} (m : z ∈ (row B D (v.name g) k).toList) :
    z.2.value = safe o.vector g (members z) ∧ z.1.length ≤ k := by
  rcases g with u|e
  · have a := v.rows u k
    have r := a.field z m
    have w := (v.valid u k lo hi).actual (members z) (a.names ▸ List.mem_map.mpr ⟨_,m,rfl⟩)
    have ne : members z ≠ ∅ := card_pos.mp (w.2.symm ▸ lo) |>.ne_empty
    rw [safe,ite_eq_right ne,WallOutput.vector,w.2,r]
    exact ⟨rfl,by rw [← w.2, members,List.toFinset_card_of_nodup (a.support z m)]⟩
  · simp [row,Placed.name] at m
    subst z
    simp [members,safe,WallOutput.vector,v.basis_eq,strayAxis]
    exact lo

theorem value_eq (p : Item o) :
    (answer B D (v.encode p)).2.value = safe o.vector p.1 (Layout.support p) ∧
    (answer B D (v.encode p)).1.length ≤ offset p + 1 := by
  rw [← v.support_eq]
  let R := row B D (v.name p.1) (p.2.1.val+1)
  by_cases hi : p.2.2.val < R.size
  · have m : choiceAt R p.2.2.val ∈ R.toList := by
      simp [choiceAt,hi]
    exact v.row_item p.1 (Nat.succ_pos _) (p.2.1.isLt.trans_le (ceiling_le _ _)) m
  · have e : answer B D (v.encode p) = ([],Tiny.zero) :=
      by show choiceAt R p.2.2.val = _; simp [choiceAt,Array.getElem?_eq_none (Nat.le_of_not_gt hi)]
    rw [e]
    exact ⟨by simp [members,safe]; rfl, Nat.zero_le _⟩

end Linked
end UMP.UnitRoot
