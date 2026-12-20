import UMP.WallProbeSideEntries
import UMP.HIWallAnchorTree

/-! # Simultaneous positions for the resting ordinary children

The remaining type refers only to a wall and a real support, not to a
functional, a balance proof, or a determinant. An inherited empty child is
kept. It provides the starting position when the parent tip lies in it.
-/

namespace UMP.HI.PhaseLink.Reduced.Static.Dormant

open Dictionary Config Cover Finset Augment Peel Reverse Sum
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N : ℕ} (s : UMP.Selection n)
    (Z : Finset (Fin r)) (t : State (Node n r N) F) (j : ℕ)
    (H : Wall n r N) (P : UMP.Selection n)

abbrev D := {i : ↥(wallKids s Z t j H) //
  lookupTip s Z t j H ∉ i.val ∧ localSupport P i.val = ∅}

def kept : Residual s Z t j H P → Prop
  | inl i => ¬ (lookupTip s Z t j H ∉ i.val ∧ localSupport P i.val = ∅)
  | inr none => True
  | inr (some z) => ∀ i : D s Z t j H P, z.val ≠ Records.wallBud s Z t j i.val.val

instance keptDecidable : DecidablePred (kept s Z t j H P) := by
  rintro (i|(_|z)) <;> simp only [kept] <;> infer_instance

abbrev K := {x : Residual s Z t j H P // kept s Z t j H P x}

variable {s Z t j H P} [Field F] {A : PairMatrix F r n}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}

/-- This is local to a sibling set. The analogous map on nested walls
would fail to be injective because of inheritance. -/
theorem bud_injective (c : Contacts h t j ps) (H : Wall n r N) :
    Function.Injective (fun i : ↥(wallKids s Z t j H) => Records.wallBud s Z t j i.val) := by
  intro i k e
  have si := Records.split_read c (kid_data i).1
  have sk := Records.split_read c (kid_data k).1
  have same := c.reduced_external_buds.unique _ si.1 _ sk.1 e
  have tip : lookupTip s Z t j i.val = lookupTip s Z t j k.val := congrArg Prod.fst same
  by_contra ne
  exact disjoint_left.mp (c.src.kid_disjoint i k ne) si.2.1 (tip.symm ▸ sk.2.1)

theorem bud_direct (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (i : ↥(wallKids s Z t j H)) (out : lookupTip s Z t j H ∉ i.val) :
    Records.wallBud s Z t j i.val ∈ directSites s Z t j H := by
  have par := Records.split_read c cut
  have ch := (c.src.wallKids_child cut).mp i.property
  have sp := Records.split_read c ch.1
  have ne := mt (c.reduced_external_buds.inherited_iff cut ch par sp).1.mp out
  obtain ⟨inside,direct,_⟩ := c.reduced_external_buds.ordinary_position cut ch par sp ne
  exact mem_filter.mpr ⟨inside,fun k => direct _ ((c.src.wallKids_child cut).mp k.property)⟩

theorem bud_uncovered (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (P : UMP.Selection n) (i : ↥(wallKids s Z t j H)) (out : lookupTip s Z t j H ∉ i.val) :
    Records.wallBud s Z t j i.val ∈ Named.uncovered (region s Z t j (s ∆ P))
      (gate s Z t j (s ∆ P) H) (kidGate s Z t j (s ∆ P) H) := by
  obtain ⟨inside,direct⟩ := mem_filter.mp (bud_direct c cut i out)
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨?_,inside⟩,direct⟩
  rw [region,mem_band]
  exact .inr ⟨_,(Records.split_read c (kid_data i).1).1,.inr rfl⟩

variable (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)

def budAt (i : D s Z t j H P) : Residual s Z t j H P :=
  inr (some ⟨Records.wallBud s Z t j i.val.val,bud_uncovered c cut P i.val i.property.1⟩)

def unpack : Shell.Border.Marked (D s Z t j H P) (K s Z t j H P) → Residual s Z t j H P
  | inl i => inl i.val
  | inr (inl i) => budAt c cut i
  | inr (inr k) => k.val

theorem budAt_injective : Function.Injective (budAt (P := P) c cut) := by
  intro i k e
  apply Subtype.ext
  apply bud_injective c H
  exact congrArg Subtype.val (Option.some.inj (Sum.inr.inj e))

theorem budAt_out (i : D s Z t j H P) : ¬kept s Z t j H P (budAt c cut i) :=
  fun ok => ok i rfl

omit [Field F] in
theorem tip_out (i : D s Z t j H P) : ¬kept s Z t j H P (inl i.val) :=
  fun ok => ok i.property

theorem unpack_bijective : Function.Bijective (unpack (P := P) c cut) := by
  constructor
  · rintro (i|i|i) (k|k|k) e
    · exact congrArg inl (Subtype.ext (Sum.inl.inj e))
    · exact nomatch e
    · exact (tip_out i ((show k.val = inl i.val from e.symm) ▸ k.property)).elim
    · exact nomatch e
    · exact congrArg inr (congrArg inl (budAt_injective c cut e))
    · exact (budAt_out c cut i ((show k.val = budAt c cut i from e.symm) ▸ k.property)).elim
    · exact (tip_out k ((show i.val = inl k.val from e) ▸ i.property)).elim
    · exact (budAt_out c cut k ((show i.val = budAt c cut k from e) ▸ i.property)).elim
    · exact congrArg inr (congrArg inr (Subtype.ext e))
  · intro x
    by_cases ok : kept s Z t j H P x
    · exact ⟨inr (inr ⟨x,ok⟩),rfl⟩
    rcases x with i|(_|z)
    · exact ⟨inl ⟨i,not_not.mp ok⟩,rfl⟩
    · exact (ok trivial).elim
    · simp only [kept,not_forall,not_not] at ok
      obtain ⟨i,e⟩ := ok
      exact ⟨inr (inl i),congrArg inr (congrArg some (Subtype.ext e.symm))⟩

noncomputable def layout : Shell.Border.Marked (D s Z t j H P) (K s Z t j H P) ≃
    Residual s Z t j H P :=
  Equiv.ofBijective (unpack c cut) (unpack_bijective c cut)

end UMP.HI.PhaseLink.Reduced.Static.Dormant
