import UMP.WallJoinMatch
import UMP.WallJoinMatrix

/-! # Equality of the actual columns at corresponding positions

A terminal refers to its chosen cached column, not a predetermined
normalization of the column. Thus no entry-specific scaling is introduced.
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
variable [Field F] {A : PairMatrix F r n} {h : Completed A s Z}
open Matrix

def realizeName (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (prev : Cache n r N F) (P : UMP.Selection n) : Name n r N → Aug n r N → F
  | inl C => Named.pad _ F (atVector s Z t j C (prev C)
      (localSupport P C).card (localSupport P C))
  | inr (some z) => Named.pad _ F (axis s Z z)
  | inr none => Pi.single none 1

theorem local_col (can : Canonical s Z t j H prev P)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (y : Dormant.K s Z t j H P) :
    (commonPanel s Z t j H prev).col (can.locate y.val) =
      realizeName s Z t j prev P (localName s Z t j H P y.val) := by
  rcases y with ⟨(i|(_|z)),m⟩
  · change Named.pad _ F (cachedColumn s Z t j H prev (can.record i)) =
      realizeName s Z t j prev P (localName s Z t j H P (inl i))
    rw [can.cached_eq,localName]
    split
    · rename_i empty
      have tip := kept_tip m empty
      have ch := (c.src.wallKids_child cut).mp i.property
      have eq : lookupTip s Z t j i.val = lookupTip s Z t j H :=
        congrArg Prod.fst ((c.reduced_external_buds.inherited_iff cut ch
          (split_read c cut) (split_read c ch.1)).1.mpr tip)
      rw [empty,card_empty,atVector,ite_eq_left rfl,eq]
      rfl
    · rfl
  · exact commonPanel_probe _ _ _ _ _ _
  · exact commonPanel_body s Z t j H prev (inr (directSite z))

theorem terminal_exit (v : Valid s Z t j H prev (extract xs))
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (pre : Prefixes xs) (i : Fin xs.length)
    (term : TerminalAddress xs (inr (inl i))) (own : (xs.get i).owner = inr C) :
    let P := decode s Z t j H (extract xs)
    (xs.get i).exit.value =
      atVector s Z t j C (prev C) (localSupport P C).card (localSupport P C) := by
  intro P
  obtain ⟨mc,_,rep⟩ := table_child c cut (onTable _ (xs.get_mem i)) own
  have code := decoded v c cut valid ⟨C,mc⟩
  have num : (xs.get i).index = (extract xs).count C := terminal_count term own
  have pos := (table_pos c cut (onTable _ (xs.get_mem i))).trans_eq num
  have choice := extract_choose pre (xs.get_mem i) own
  rw [num] at choice
  have nz := (v.2 C mc).2 pos
  have actual : (xs.get i).support = some ((extract xs).terminal C) := by
    rw [← choice,terminal,ite_eq_right pos.ne']
    cases e : (extract xs).choose C ((extract xs).count C) with
    | none => exact (nz e).elim
    | some => rfl
  have out := congrArg (fun p : Records.Pair n r N F => p.exit.value) rep.symm
  change (xs.get i).exit.value =
    column (prev C) (xs.get i).index (xs.get i).support at out
  change localSupport P C = (extract xs).terminal C ∧
    (localSupport P C).card = (extract xs).count C at code
  rw [out,num,actual,code.2,code.1,atVector,ite_eq_right pos.ne']
  rfl

theorem physical_col (v : Valid s Z t j H prev (extract xs))
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (pre : Prefixes xs) (x : EndsAt xs) (term : TerminalAddress xs x)
    (m : survive s Z t j H xs (collapseKey xs x)) :
    (physicalPanel s Z t j H xs).col x =
      realizeName s Z t j prev (decode s Z t j H (extract xs))
        (physicalName s Z t j H (collapseKey xs x)) := by
  rcases x with (e|C)|(i|(_|_))
  · rw [panel_col _ _ _ _ _ _ _ (by simp [probe])]
    rfl
  · rw [panel_col _ _ _ _ _ _ _ (by simp [probe])]
    have out : lookupTip s Z t j H ∉ C := m.2.2.resolve_left (by decide)
    simp [rawValue,first,entrance,out,collapseKey,physicalName,realizeName]
  · rw [panel_col _ _ _ _ _ _ _ (by simp [probe]),rawValue,collapseKey,owner]
    cases eq : (xs.get i).owner with
    | inl e =>
      have rep := (table_atom c cut (onTable _ (xs.get_mem i)) eq).2
      rw [← rep]
      rfl
    | inr C =>
      exact congrArg (Named.pad _ F) (terminal_exit v c cut valid onTable pre i term eq)
  · rw [panel_col _ _ _ _ _ _ _ (by simp [probe])]
    rfl
  · exact panel_probe s Z t j H xs

theorem same_col (v : Valid s Z t j H prev (extract xs))
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (pre : Prefixes xs) (can : Canonical s Z t j H prev (decode s Z t j H (extract xs)))
    (x : EndsAt xs) (u : EndSet s Z t j H xs) (term : TerminalAddress xs x)
    (eq : collapseKey xs x = u.val) :
    (physicalPanel s Z t j H xs).col x =
      (commonPanel s Z t j H prev).col (can.locate (bijection v c cut valid u).val) := by
  have m : survive s Z t j H xs (collapseKey xs x) := eq.symm ▸ u.property
  rw [local_col can c cut,corresponding,physical_col v c cut valid onTable pre x term m,eq]

omit [Field F] in
/-- A forbidden contact cannot join two different surviving positions. -/
theorem clash_same {x y : EndKey n r N}
    (a : survive s Z t j H xs x) (b : survive s Z t j H xs y)
    (cl : clash (lookupTip s Z t j H) x y = true) : x = y := by
  rcases x with ⟨(e|C),(_|_)⟩|(_|_) <;> rcases y with ⟨(f|J),(_|_)⟩|(_|_) <;>
    simp only [clash,decide_eq_true_eq,Bool.false_eq_true] at cl
  · subst J
    rfl
  · exact (a.2.1.ne' (b C a.1 cl)).elim
  · exact (b.2.1.ne' (a J b.1 cl)).elim

end UMP.HI.PhaseLink.Reduced.Static.Join
