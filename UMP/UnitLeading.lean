import UMP.UnitHere

/-!
# Selecting the first copy of an entrance by a local address

Only a present offset different from zero is a later copy. Gaps
contribute a single placeholder, so they always pass the test.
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

def leading : Ticket n r N × Bool → Bool
  | (.inl _,_) => true
  | (.inr (_,_,u),b) => b || decide (u.getD 0 = 0)

theorem Agrees.first {v : Row n r N F} {a : Entry n r N F} (g : Agrees v a) {u : Option ℕ}
    (m : u ∈ indices v) :
    u.getD 0 = 0 ↔ u.map (fun i => members (choiceAt v i)) = a.ids.head? := by
  cases u with
  | none =>
    have e : v.size = 0 := by
      by_contra ne
      simp [indices,ne] at m
    simp [g.empty.mp e]
  | some i =>
    have hi := index_bound m
    have hz := Nat.zero_lt_of_lt hi
    have za : 0 < a.ids.length := g.size ▸ hz
    rw [List.head?_eq_getElem?]
    simp only [Option.getD_some,Option.map_some,(g.item hi).2,List.getElem?_eq_getElem za,
      Option.some.injEq,g.distinct.getElem_inj_iff]

theorem leading_eq {e : Ticket n r N × Bool} (d : Aligned a D prev) (m : legal a D e.1) :
    leading e = Visible.leading prev (explain s Z t j H prev a D e.1,e.2) := by
  rcases e with ⟨u|⟨q,k,o⟩,b⟩
  · rfl
  simp only [leading,Visible.leading,explain,Records.materialize,
    (d q m.1 k).first m.2]
  rfl

end UMP.UnitWall
