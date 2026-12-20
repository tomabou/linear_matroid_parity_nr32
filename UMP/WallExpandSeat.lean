import UMP.WallExpand

/-! # The positions left after the later entrances are paired

Projecting to an owner and an endpoint is injective on the joints
that remain. Only the first entrance and last exit of each used
owner survive this projection, including in the presence of gaps.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Records.Plan
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Shell.Chain
set_option synthInstance.maxSize 4096

namespace Seat
variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {t : State (Node n r N) F} {H C : Wall n r N} {xs : List (Pair n r N F)}

abbrev Index (xs : List (Pair n r N F)) := Rest (owner xs) (step xs) Bool

def addr (x : Index xs) : Address xs Bool := Shell.Chain.project (owner xs) x.val

def key (x : Index xs) : EndKey n r N := collapseKey xs (addr x)

abbrev start (xs : List (Pair n r N F)) : Index xs := Anchor.slot (owner xs) (step xs) false

theorem last_max (pre : Prefixes xs) {i : Fin xs.length}
    (last : ¬∃ q, Shell.Chain.prev (owner xs) (step xs) i q) (a : Fin xs.length)
    (same : owner xs a = owner xs i) : step xs a ≤ step xs i := by
  by_contra! gt
  apply last
  rcases (show step xs i + 1 ≤ step xs a by omega).eq_or_lt with eq|lt
  · exact ⟨a,same.symm,eq⟩
  obtain ⟨q,x,y⟩ := Shell.Chain.Prefix.earlier _ _ pre a _ lt
  exact ⟨q,(x.trans same).symm,y.symm⟩

theorem key_injective (pre : Prefixes xs) :
    Function.Injective (key (xs := xs)) := by
  rintro ⟨u,hu⟩ ⟨v,hv⟩ eq
  apply Subtype.ext
  change u = v
  rcases u with i|i|b <;> rcases v with l|l|d <;>
    simp only [key,collapseKey,addr,Shell.Chain.project,Sum.map_inl,Sum.map_inr,id_eq,Sum.inl.injEq,
      Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq,and_true,and_false] at eq ⊢ <;>
    try contradiction
  · have a : step xs i = 0 := of_decide_eq_true hu
    have b : step xs l = 0 := of_decide_eq_true hv
    exact pre.1 (Prod.ext eq (a.trans b.symm))
  · simp only [keep,decide_eq_true_eq] at hu hv
    exact pre.1 (Prod.ext eq (le_antisymm (last_max pre hv _ eq)
      (last_max pre hu _ eq.symm)))
  · exact eq

theorem covers_owner (pre : Prefixes xs) (i : Fin xs.length) (b : Bool) :
    ∃ x : Index xs, key x = .inl (owner xs i,b) := by
  cases b
  · have head : ∃ q, owner xs q = owner xs i ∧ step xs q = 0 := by
      by_cases z : step xs i = 0
      · exact ⟨_,rfl,z⟩
      exact Shell.Chain.Prefix.earlier _ _ pre i _ (Nat.pos_of_ne_zero z)
    obtain ⟨q,eq,z⟩ := head
    refine ⟨⟨.inl q,decide_eq_true z⟩,?_⟩
    change Sum.inl (owner xs q,false) = _
    rw [eq]
  · let I := univ.filter fun q => owner xs q = owner xs i
    have ne : I.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    obtain ⟨q,mq,big⟩ := I.exists_max_image (step xs) ne
    have eq := (mem_filter.mp mq).2
    have last : ¬∃ l, Shell.Chain.prev (owner xs) (step xs) q l := by
      rintro ⟨l,x,y⟩
      have := big l (mem_filter.mpr ⟨mem_univ _,x.symm.trans eq⟩)
      omega
    refine ⟨⟨.inr (.inl q),by simpa only [keep,decide_eq_true_eq]⟩,?_⟩
    change Sum.inl (owner xs q,true) = _
    rw [eq]

theorem covers (pre : Prefixes xs) {u : EndKey n r N}
    (hu : survive s Z t j H xs u) : ∃ x : Index xs, key x = u := by
  rcases u with ⟨e|C,b⟩|b
  · obtain ⟨p,mp,eq⟩ := extract_atom.mp hu
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mp
    rw [← eq]
    exact covers_owner pre i b
  · obtain ⟨p,mp,eq,_⟩ := extract_max hu.2.1
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mp
    rw [← eq]
    exact covers_owner pre i b
  · exact ⟨⟨.inr (.inr b),rfl⟩,rfl⟩

variable [Field F] {A : PairMatrix F r n} {ps : List (Frozen.Pivot (Node n r N))}
    {h : Completed A s Z} {prev : Cache n r N F}

theorem terminal (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (pre : Prefixes xs) (x : Index xs) :
    TerminalAddress xs (addr x) := by
  rcases x with ⟨i|i|b,hx⟩
  · exact True.intro
  · intro p mp same
    obtain ⟨a,rfl⟩ := List.mem_iff_get.mp mp
    simp only [keep,decide_eq_true_eq] at hx
    have le := last_max pre hx a same
    have pos := table_pos c mh (onTable _ (xs.get_mem i))
    dsimp only [step] at le
    omega
  · exact True.intro

end Seat
end UMP.HI.PhaseLink.Reduced.Static.Records.Plan
