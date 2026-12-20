import UMP.HIPivot

/-!
# Which contacts survive a blossom insertion

The fresh tip and bud split old contacts by the precise mask. The
retiring vertex and the new tip have no external contacts. Moreover,
all old vertices already confined to one side keep their entire rows
and columns, including the zero entries at new positions.
-/

namespace UMP.HI.Step2
open Frozen
variable {V F : Type*} [DecidableEq V] [Field F]
  {s : Step2 V} {base : V → Bool} {A : V → V → F} {x y : V}

namespace Valid

theorem bud_tip (h : s.Valid base A) : Adj (s.after A) s.bud s.tip := by
  have hn := s.copy.diagonal A h.ins
  have arc : s.after A s.pivot.row s.pivot.col ≠ 0 := by
    simpa [after,Insertion.update] using hn
  cases e : s.tipRow
  · exact Or.inl (by simpa [pivot,e] using arc)
  · exact Or.inr (by simpa [pivot,e] using arc)

/-- HI Lemma 4.3, including the converse on precisely the retained side. -/
theorem tip (h : s.Valid base A) (hx : s.old x) :
    Adj (s.after A) s.tip x ↔ s.inside x = true ∧ Adj A s.c x := by
  have r := hx.row
  have c := hx.col
  cases e : s.tipRow
  · rw [h.preserved.col (h.sideT.trans e),h.bip.col (h.side.trans e)]
    have eq : s.tip = s.pivot.col := by simp [pivot,e]
    rw [after,Insertion.update,ite_eq_right r,ite_eq_left eq,s.copy.contact_col A h.ins]
    simp [copy,e]
  · rw [h.preserved.row (h.sideT.trans e),h.bip.row (h.side.trans e)]
    have eq : s.tip = s.pivot.row := by simp [pivot,e]
    rw [after,Insertion.update,ite_eq_right c,ite_eq_left eq,s.copy.contact_row A h.ins]
    simp [copy,e]

theorem bud (h : s.Valid base A) (hx : s.old x) :
    Adj (s.after A) s.bud x ↔ s.inside x = false ∧ Adj A s.g x := by
  have r := hx.row
  have c := hx.col
  cases e : s.tipRow
  · rw [h.preserved.row (h.sideB.trans (by simp [e])),h.bip.row (h.sideG.trans (by simp [e]))]
    have eq : s.bud = s.pivot.row := by simp [pivot,e]
    rw [after,Insertion.update,ite_eq_right c,ite_eq_left eq,s.copy.contact_row A h.ins]
    simp [copy,e]
  · rw [h.preserved.col (h.sideB.trans (by simp [e])),h.bip.col (h.sideG.trans (by simp [e]))]
    have eq : s.bud = s.pivot.col := by simp [pivot,e]
    rw [after,Insertion.update,ite_eq_right r,ite_eq_left eq,s.copy.contact_col A h.ins]
    simp [copy,e]

/-- Both links attaching a new dummy to the search tree actually exist. -/
theorem links (h : s.Valid base A) :
    Adj (s.after A) s.c s.bud ∧ Adj (s.after A) s.bud s.tip ∧ Adj (s.after A) s.tip s.g :=
  ⟨((h.bud h.old_c).mpr ⟨h.pred,h.arc.symm⟩).symm,h.bud_tip,(h.tip h.old_g).mpr ⟨h.gone,h.arc⟩⟩

omit [DecidableEq V] in
theorem outside (h : s.Valid base A) (ho : s.inside x = false) : s.old x :=
  ⟨fun eq => Bool.noConfusion (h.b.symm.trans (eq ▸ ho)),
   fun eq => Bool.noConfusion (h.t.symm.trans (eq ▸ ho))⟩

theorem no_tip (h : s.Valid base A) (ho : s.inside x = false) :
    ¬ Adj (s.after A) s.tip x := by
  rw [h.tip (h.outside ho),ho]
  simp

theorem retired (h : s.Valid base A) (ho : s.inside x = false) :
    ¬ Adj (s.after A) s.g x := by
  cases e : s.tipRow
  · rw [h.preserved.row (h.sideG.trans (by simp [e])),old_old h.old_g (h.outside ho)]
    have row : s.copy.row = s.g := by simp [copy,e]
    rw [← row]
    exact not_not.mpr (s.copy.retire_row A h.ins e ho)
  · rw [h.preserved.col (h.sideG.trans (by simp [e])),old_old (h.outside ho) h.old_g]
    have col : s.copy.col = s.g := by simp [copy,e]
    rw [← col]
    exact not_not.mpr (s.copy.retire_col A h.ins e ho)

/-- Previously confined vertices do not even change values or gain
contacts with the two fresh positions. -/
theorem protect (h : s.Valid base A) (hx : s.old x)
    (locality : ∀ y, Adj A x y → s.inside x = s.inside y) (y : V) :
    s.after A x y = A x y ∧ s.after A y x = A y x := by
  have row := s.copy.protected_row A h.ins (i := x) (fun j ne =>
    Classical.byContradiction fun nz => ne (locality j (.inl nz)))
  have col := s.copy.protected_col A h.ins (j := x) (fun i ne =>
    Classical.byContradiction fun nz => ne (locality i (.inr nz)).symm)
  constructor
  · rw [after,Insertion.update,ite_eq_right hx.row]
    split
    · next he =>
      rw [row.1]
      symm
      by_contra hn
      exact (h.old_of_adj (x := y) (.inr hn)).col he
    · exact row.2 _
  · rw [after,Insertion.update,ite_eq_right hx.col]
    split
    · next he =>
      rw [col.1]
      symm
      by_contra hn
      exact (h.old_of_adj (x := y) (.inl hn)).row he
    · exact col.2 _

theorem unchanged (h : s.Valid base A) (hx : s.old x)
    (locality : ∀ y, Adj A x y → s.inside x = s.inside y) :
    Adj (s.after A) x y ↔ Adj A x y := by
  obtain ⟨a,b⟩ := h.protect hx locality y
  rw [Adj,Adj,a,b]

/-- Connect this executable step with the previously verified reverse
Schur reduction and the laminar merger history. -/
theorem history {R C : Set V} {B : V → V → F} {ps : List (Pivot V)}
    {H : Pivot V → Set V} (h : s.Valid base A) (prior : Pivot.History R C B H A ps)
    (mask : ∀ x, s.inside x = true ↔ x ∈ H s.pivot)
    (r : s.pivot.row ∉ R) (c : s.pivot.col ∉ C)
    (prev : ∀ q ∈ ps, Pivot.Before H q s.pivot) :
    Pivot.History R C B H (s.after A) (s.pivot :: ps) := by
  have merged : Pivot.Merge H s.copy s.pivot := by
    refine ⟨rfl,(mask _).mp ?_,(mask _).mp ?_,mask,mask⟩ <;>
      cases e : s.tipRow <;> simp [pivot,e,h.t,h.b]
  exact .add s.copy s.pivot prior h.ins merged r c prev

end Valid
end UMP.HI.Step2
