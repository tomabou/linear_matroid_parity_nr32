import UMP.WallDormantIndex
import UMP.WallExpand

/-! # Comparing the two sets of surviving positions

Use a concrete node for every axis, including the inherited tip. A
nonempty child contributes a single terminal slot, indexed by the wall.
The extra test position is the only slot without a name. None of these
comparisons use the scalar values of a test or a balance hypothesis.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Sum
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s P : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {H C : Wall n r N} {prev : Cache n r N F} {xs : List (Records.Pair n r N F)}
    {d : Plan n r N} {ps : List (Frozen.Pivot (Node n r N))}

abbrev Name (n r N : ℕ) := Wall n r N ⊕ Option (Node n r N)

def physicalName (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) : EndKey n r N → Name n r N
  | inl (inl e,b) => inr (some (inl (e,b)))
  | inl (inr C,false) => inr (some (wallBud s Z t j C))
  | inl (inr C,true) => inl C
  | inr false => inr (some (lookupTip s Z t j H))
  | inr true => inr none

def localName (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (P : UMP.Selection n) :
    Residual s Z t j H P → Name n r N
  | inl i => if localSupport P i.val = ∅ then inr (some (lookupTip s Z t j H)) else inl i.val
  | inr z => inr (z.map Subtype.val)

variable [Field F] {A : PairMatrix F r n} {h : Completed A s Z}

theorem tip_ne_bud (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (mc : C ∈ cuts s Z t j) :
    lookupTip s Z t j H ≠ wallBud s Z t j C := by
  intro eq
  let x := lookupTip s Z t j H
  have l := (split_read c cut).1
  have mr := (split_read c mc).1
  have a : (1 : ℤ) ≤ ∑ q ∈ keptPairs s Z t j, if x = q.1 then (1 : ℤ) else 0 := by
    apply le_trans _ (single_le_sum (f := fun q : Node n r N × Node n r N =>
      if x = q.1 then (1 : ℤ) else 0) (fun _ _ => by split <;> decide) l)
    simp [x]
  have b : (1 : ℤ) ≤ ∑ q ∈ keptPairs s Z t j, if x = q.2 then (1 : ℤ) else 0 := by
    apply le_trans _ (single_le_sum (f := fun q : Node n r N × Node n r N =>
      if x = q.2 then (1 : ℤ) else 0) (fun _ _ => by split <;> decide) mr)
    simp [x,eq]
  have total := c.src.dummy_cover x
  rw [Frozen.degree,sum_add_distrib,Frozen.hit] at total
  split at total <;> omega

theorem real_ne (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (e : Fin n) (b : Bool) :
    inl (e,b) ≠ lookupTip s Z t j H ∧ inl (e,b) ≠ wallBud s Z t j H := by
  have out := c.src.dummy_disjoint (.inl (e,b))
  exact ⟨fun eq => out ⟨_,(split_read c cut).1,.inl eq⟩,
    fun eq => out ⟨_,(split_read c cut).1,.inr eq⟩⟩

theorem ordinary_inj (c : Contacts h t j ps)
    {C J : Wall n r N} (mc : C ∈ wallKids s Z t j H) (mj : J ∈ wallKids s Z t j H)
    (eq : wallBud s Z t j C = wallBud s Z t j J) : C = J :=
  congrArg Subtype.val ((show (⟨C,mc⟩ : ↥(wallKids s Z t j H)) = ⟨J,mj⟩ from Dormant.bud_injective c H eq))

theorem physical_inj (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j) :
    Function.Injective (fun x : EndSet s Z t j H xs => physicalName s Z t j H x.val) := by
  rintro ⟨(⟨e,b⟩|b),m⟩ ⟨(⟨f,d⟩|d),u⟩ eq
  · rcases e with e|C <;> rcases f with f|J
    · simpa [physicalName] using eq
    · cases d <;> simp only [physicalName,Sum.inr.injEq,Option.some.injEq,
        reduceCtorEq] at eq
      exact ((real_ne c (kid_data ⟨J,u.1⟩).1 e b).2 eq).elim
    · cases b <;> simp only [physicalName,Sum.inr.injEq,Option.some.injEq,
        reduceCtorEq] at eq
      exact ((real_ne c (kid_data ⟨C,m.1⟩).1 f d).2 eq.symm).elim
    · cases b <;> cases d <;> simp only [physicalName,Sum.inr.injEq,Sum.inl.injEq,
        Option.some.injEq,reduceCtorEq] at eq
      · have same := ordinary_inj c m.1 u.1 eq
        subst J
        rfl
      · subst J
        rfl
  · rcases e with e|C
    · cases d <;> simp [physicalName] at eq
      exact ((real_ne c cut e b).1 eq).elim
    · cases b <;> cases d <;> simp [physicalName] at eq
      exact (tip_ne_bud c cut (kid_data ⟨C,m.1⟩).1 eq.symm).elim
  · rcases f with f|J
    · cases b <;> simp [physicalName] at eq
      exact ((real_ne c cut f d).1 eq.symm).elim
    · cases b <;> cases d <;> simp [physicalName] at eq
      exact (tip_ne_bud c cut (kid_data ⟨J,u.1⟩).1 eq).elim
  · cases b <;> cases d <;> simp_all [physicalName]

omit [Field F] in
theorem kept_tip {i : ↥(wallKids s Z t j H)}
    (m : Dormant.kept s Z t j H P (inl i)) (a : localSupport P i.val = ∅) :
    lookupTip s Z t j H ∈ i.val := by
  by_contra no
  exact m ⟨no,a⟩

theorem local_inj (c : Contacts h t j ps) :
    Function.Injective (fun x : Dormant.K s Z t j H P => localName s Z t j H P x.val) := by
  rintro ⟨(i|(_|z)),m⟩ ⟨(l|(_|v)),u⟩ eq
  · suffices i = l by subst l; rfl
    simp only [localName] at eq
    split at eq <;> split at eq
    · rename_i a b
      by_contra no
      exact disjoint_left.mp (c.src.kid_disjoint i l no) (kept_tip m a) (kept_tip u b)
    · contradiction
    · contradiction
    · exact Subtype.ext (Sum.inl.inj eq)
  · simp only [localName,Option.map_none] at eq
    split at eq <;> simp at eq
  · simp only [localName,Option.map_some] at eq
    split at eq
    · rename_i a
      exact ((mem_filter.mp v.property).2 i
        ((Option.some.inj (Sum.inr.inj eq)) ▸ kept_tip m a)).elim
    · contradiction
  · simp only [localName,Option.map_none] at eq
    split at eq <;> simp at eq
  · rfl
  · simp [localName] at eq
  · simp only [localName,Option.map_some] at eq
    split at eq
    · rename_i a
      exact ((mem_filter.mp z.property).2 l
        ((Option.some.inj (Sum.inr.inj eq)).symm ▸ kept_tip u a)).elim
    · contradiction
  · simp [localName] at eq
  · have same : z = v := Subtype.ext (Option.some.inj (Sum.inr.inj eq))
    subst v
    rfl

end UMP.HI.PhaseLink.Reduced.Static.Join
