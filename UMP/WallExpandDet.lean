import UMP.WallExpandPin

/-! # The expanded physical determinant with one inherited anchor

Eliminate the later entrances and their matched exits by the unit
block determinant. There is at most one additional pinned entrance.
The surviving addresses, indexed by owner instead of record, agree
entrywise with the specified endpoint matrix. No invertibility or
balance hypothesis is imposed on the matrix.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Records.Plan
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Shell.Chain
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {t : State (Node n r N) F} {H : Wall n r N} {xs : List (Pair n r N F)}
    {A : PairMatrix F r n} {ps : List (Frozen.Pivot (Node n r N))}
    {h : Completed A s Z} {prev : Cache n r N F}

namespace Seat

theorem entry (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (xs : List (Pair n r N F))
    (B : Matrix (Address xs Bool) (Address xs Bool) F) (x y : Index xs) :
    compressed (owner xs) (step xs) (installPin s Z t j H xs B) x y =
      if pin s Z t j H xs (addr x) then (if y = start xs then 1 else 0)
      else if pin s Z t j H xs (addr y) then (if x = start xs then -1 else 0)
      else B (addr x) (addr y) := by
  simp only [compressed,Matrix.submatrix_apply,installPin,Matrix.of_apply,addr,
    Anchor.slot_iff,start]
  rfl

theorem det_kept (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (pre : Prefixes xs)
    (B : Matrix (Address xs Bool) (Address xs Bool) F)
    (D : Matrix (EndSet s Z t j H xs) (EndSet s Z t j H xs) F)
    (agree : ∀ (x y : Address xs Bool) (u v : EndSet s Z t j H xs),
      TerminalAddress xs x → TerminalAddress xs y →
      collapseKey xs x = u.val → collapseKey xs y = v.val → B x y = D u v)
    {I : Type} [Fintype I] [DecidableEq I] (f : I → Index xs)
    (inj : Function.Injective f)
    (range_eq : ∀ x, survive s Z t j H xs (key x) ↔ ∃ i, f i = x) :
    ((compressed (owner xs) (step xs) (installPin s Z t j H xs B)).submatrix f f).det =
      D.det := by
  have good (i : I) : survive s Z t j H xs (key (f i)) := (range_eq _).mpr ⟨i,rfl⟩
  let assign : I → EndSet s Z t j H xs := fun i => ⟨_,good i⟩
  have bij : Function.Bijective assign := by
    constructor
    · intro i l eq
      exact inj (key_injective pre (congrArg Subtype.val eq))
    · intro u
      obtain ⟨x,same⟩ := covers pre u.property
      obtain ⟨i,rfl⟩ := (range_eq x).mp (same.symm ▸ u.property)
      exact ⟨i,Subtype.ext same⟩
  let e := Equiv.ofBijective assign bij
  rw [← Matrix.det_submatrix_equiv_self e D]
  congr 1
  ext i l
  have no (p : I) := ((survive_iff c mh onTable pre _).mp (good p)).1
  simp only [Matrix.submatrix_apply,entry,no,Bool.false_eq_true,ite_false]
  exact agree _ _ _ _ (terminal c mh onTable pre (f i)) (terminal c mh onTable pre (f l)) rfl rfl

end Seat

/-- Each selected entrance in a later stage uses just the previous exit.
If the inheriting child moved, even its first entrance is private.
The determinant equality holds for singular and unbalanced selections. -/
theorem det_physical (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (pre : Prefixes xs)
    (B : Matrix (Address xs Bool) (Address xs Bool) F)
    (D : Matrix (EndSet s Z t j H xs) (EndSet s Z t j H xs) F)
    (agree : ∀ (x y : Address xs Bool) (u v : EndSet s Z t j H xs),
      TerminalAddress xs x → TerminalAddress xs y →
      collapseKey xs x = u.val → collapseKey xs y = v.val → B x y = D u v) :
    (physical s Z t j H xs B).det = D.det := by
  rw [physical,det_expanded (owner xs) (step xs) _ pre]
  by_cases used : ∃ p : Seat.Index xs, pin s Z t j H xs (Seat.addr p) = true
  · obtain ⟨p,pp⟩ := used
    let M := compressed (owner xs) (step xs) (installPin s Z t j H xs B)
    have ne : p ≠ Seat.start xs := by
      intro e
      rw [e] at pp
      contradiction
    have locked (x : Seat.Index xs) :
        pin s Z t j H xs (Seat.addr x) = true ↔ x = p :=
      ⟨fun px => Seat.pin_unique c mh onTable pre px pp,fun e => e.symm ▸ pp⟩
    have row (x : Seat.Index xs) : M p x = if x = Seat.start xs then 1 else 0 := by
      simp only [M,Seat.entry,pp,ite_true]
    have col (x : Seat.Index xs) : M x p = if x = Seat.start xs then -1 else 0 := by
      by_cases e : x = p
      · subst x
        simp only [row,ite_eq_right ne]
      · simp only [M,Seat.entry,locked,ite_eq_right e,ite_true]
    rw [Anchor.drop_two M ne row col]
    apply Seat.det_kept c mh onTable pre B D agree _ Subtype.val_injective
    intro x
    rw [Seat.survive_iff c mh onTable pre,← Bool.not_eq_true,locked]
    exact ⟨fun ⟨a,b⟩ => ⟨⟨x,a,b ⟨p,pp⟩⟩,rfl⟩,by
      rintro ⟨⟨y,a,b⟩,rfl⟩
      exact ⟨a,fun _ => b⟩⟩
  · apply Seat.det_kept c mh onTable pre B D agree id Function.injective_id
    intro x
    rw [Seat.survive_iff c mh onTable pre,← Bool.not_eq_true]
    exact iff_of_true ⟨fun e => used ⟨x,e⟩,fun ex => (used ex).elim⟩ ⟨x,rfl⟩

end UMP.HI.PhaseLink.Reduced.Static.Records.Plan
