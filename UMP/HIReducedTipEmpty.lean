import UMP.HIReducedTipSurface
import UMP.ShellResting

/-!
# A dormant cut has at most one visible cofactor coordinate

The surplus side has one extra slot. Each non-tip there is a bud and
can be injected into the tips on the other side. This proof never
assumes in advance that the boundary tip lies on the surplus side.
-/

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open UMP.Shell.Contact UMP.Shell.Border

variable {F : Type} [Field F]

def IsTip {V : Type} (P : Finset (V × V)) (z : V) := ∃ e ∈ P, e.1 = z

theorem cofactor_support {V C : Type} [Fintype C] [DecidableEq C]
    {P : Finset (V × V)} {u : Option C → V} {v : C → V}
    {M : Matrix (Option C) C F}
    (inj : Function.Injective u) (uniq : ∀ e ∈ P, ∀ f ∈ P, e.1 = f.1 → e = f)
    (mate : ∀ i, ¬IsTip P (u i) → ∃ e ∈ P, e.2 = u i ∧ ∃ j, e.1 = v j)
    (quiet : ∀ i j, IsTip P (u i) → IsTip P (v j) → M i j = 0)
    (z : Option C) (nz : cofactor M z ≠ 0) : IsTip P (u z) := by
  classical
  let big := univ.filter fun i => IsTip P (u i)
  let small := univ.filter fun j => IsTip P (v j)
  have gain : bigᶜ.card ≤ small.card := by
    have meet (i : ↥(bigᶜ)) :
        ∃ j : ↥small, ∃ e ∈ P, e.2 = u i ∧ e.1 = v j := by
      have out : ¬ IsTip P (u i) := fun h => (mem_compl.mp i.property)
        (mem_filter.mpr ⟨mem_univ _,h⟩)
      obtain ⟨e,m,l,j,r⟩ := mate i out
      exact ⟨⟨j,mem_filter.mpr ⟨mem_univ _,e,m,r⟩⟩,e,m,l,r⟩
    let g := fun i => (meet i).choose
    have gi : Function.Injective g := by
      intro i j eq
      obtain ⟨e,he,l,r⟩ := (meet i).choose_spec
      obtain ⟨f,hf,p,q⟩ := (meet j).choose_spec
      change e.1 = v (g i) at r
      change f.1 = v (g j) at q
      have same := uniq e he f hf (r.trans ((congrArg (fun k : ↥small => v k) eq).trans q.symm))
      exact Subtype.ext (inj (l.symm.trans ((congrArg Prod.snd same).trans p)))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g gi
  have count : smallᶜ.card < big.card := by
    have l := card_add_card_compl big
    have r := card_add_card_compl small
    rw [Fintype.card_option] at l
    omega
  have mem := cofactor_tip M (tips := big) (buds := smallᶜ) count
    (fun i hi j nz => mem_compl.mpr fun hj =>
      nz (quiet i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)) z nz
  exact (mem_filter.mp mem).2


section

variable {V T J : Type} [DecidableEq V] [Fintype T] [DecidableEq T]
    {G : J → Gate V} {L : Frozen.Selection V T}
    (b : ∀ i, (G i).Balanced L.row L.col) (i : J)

noncomputable def largeName (k : Option (Cuts.Small G L.row L.col i)) :=
  Sum.elim L.row L.col (Cuts.big G L.row L.col i (Cuts.expand b i k))

def smallName (k : Cuts.Small G L.row L.col i) :=
  Sum.elim L.row L.col (Cuts.small G L.row L.col i k)

omit [DecidableEq T] in
theorem large_in (j : Option (Cuts.Small G L.row L.col i)) :
    largeName (L := L) b i j ∈ (G i).H :=
  Cuts.big_in G L.row L.col i _

omit [DecidableEq T] in
theorem large_mem (j : Option (Cuts.Small G L.row L.col i)) :
    largeName (L := L) b i j ∈ L.vertices := by
  unfold largeName
  cases Cuts.big G L.row L.col i (Cuts.expand b i j)
  · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))

omit [DecidableEq T] in
theorem large_inj : Function.Injective (largeName (L := L) b i) := by
  intro j k eq
  apply (Cuts.expand b i).injective
  apply Subtype.ext
  cases a : (G i).b <;> simp [largeName,Cuts.big,a] at eq
  · exact L.col_injective eq
  · exact L.row_injective eq

omit [DecidableEq T] in
theorem covered_name {x : V} (m : x ∈ L.vertices) (inside : x ∈ (G i).H) :
    (∃ k, largeName (L := L) b i k = x) ∨
      ∃ k, smallName (G := G) (L := L) i k = x := by
  obtain ⟨y,rfl⟩ : ∃ y, Sum.elim L.row L.col y = x := by
    rcases mem_union.mp m with l|r
    · obtain ⟨z,_,rfl⟩ := mem_image.mp l
      exact ⟨.inl z,rfl⟩
    · obtain ⟨z,_,rfl⟩ := mem_image.mp r
      exact ⟨.inr z,rfl⟩
  rcases Cuts.split_cover G L.row L.col i y inside with ⟨z,rfl⟩|⟨z,rfl⟩
  · exact .inl ⟨(Cuts.expand b i).symm z,by simp [largeName]⟩
  · exact .inr ⟨z,rfl⟩

omit [DecidableEq T] in
theorem large_side {base : V → Bool}
    (r : ∀ j, base (L.row j) = true) (c : ∀ j, base (L.col j) = false)
    (k : Option (Cuts.Small G L.row L.col i)) :
    base (largeName (L := L) b i k) = (G i).b := by
  cases e : (G i).b <;> simp [largeName,Cuts.big,e,r,c]

omit [DecidableEq T] in
theorem internal_ne {A : V → V → F} {j : Option (Cuts.Small G L.row L.col i)}
    {k : Cuts.Small G L.row L.col i}
    (nz : Cuts.internal G L.row L.col b (L.minor A) i j k ≠ 0) :
    Adj A (largeName (L := L) b i j) (smallName (G := G) (L := L) i k) := by
  cases e : (G i).b <;>
    simp [Cuts.internal,Cuts.alt,Cuts.big,Cuts.small,largeName,smallName,e] at nz ⊢
  · exact .inr nz
  · exact .inl nz

end

end UMP.HI.PhaseLink.Reduced
