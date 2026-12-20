import UMP.HIShellGroup
import UMP.HIShellWires
import UMP.HIShellSquare

/-! # The physical exterior of a square reduced frame -/
namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse Sum Matrix
open Face.Stair Face.Stair.Wires
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j a : ℕ} {s v Q : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {I : Type} [Fintype I] [DecidableEq I] {L : Frozen.Selection (Node n r N) I}
    {S : Support (Node n r N)}

open UMP.Shell.Border.Cuts

noncomputable def counts (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (Q : UMP.Selection n) :=
  size (groupOf s Z t j) Q

omit [Field F] in
theorem free_iff (e : Stray s Z t j) :
    0 < counts s Z t j Q (.inr e) ↔ e.val ∈ Q := by
  rw [counts,size,Face.Stair.part,group_singleton,card_pos]
  simp [Finset.Nonempty]

theorem bud_injective (c : Contacts h t j ps) :
    Function.Injective (fun i : ↥(maxima s Z t j) => bud c (inl i)) := by
  intro i k eq
  change bud c (inl i) = bud c (inl k) at eq
  apply Subtype.ext
  exact (c.reduced_external_buds.bijective (bud_external c i)).unique
    ⟨(mem_filter.mp i.property).1,(mem_filter.mp i.property).2,bud_spec c i⟩
    ⟨(mem_filter.mp k.property).1,(mem_filter.mp k.property).2,eq.symm ▸ bud_spec c k⟩

theorem bud_unreal (c : Contacts h t j ps) (i : ↥(maxima s Z t j)) (o : Origin n r) :
    bud c (inl i) ≠ embed n r (N+1) o := by
  intro eq
  apply c.src.dummy_disjoint o
  rw [← eq]
  exact (bud_external c i).1

noncomputable def outsideName (c : Contacts h t j ps) (Q : UMP.Selection n)
    (D : Finset (Fin r)) : Outside (counts s Z t j Q) ↥D → Node n r N
  | inl i => bud c (inl i)
  | inr (inl (e,b)) => inl (e.val.val,b)
  | inr (inr z) => unitRow n N z.val

theorem name_inj (c : Contacts h t j ps) (Q : UMP.Selection n) (D : Finset (Fin r)) :
    Function.Injective (outsideName c Q D) := by
  rintro (i|⟨e,b⟩|z) (k|⟨f,d⟩|w) eq
  · exact congrArg inl (bud_injective c eq)
  · exact (bud_unreal c i (.inl (f.val.val,d)) eq).elim
  · exact (bud_unreal c i (.inr w.val) eq).elim
  · exact (bud_unreal c k (.inl (e.val.val,b)) eq.symm).elim
  · obtain ⟨u,rfl⟩ := Prod.mk.inj (Sum.inl.inj eq)
    rw [show e = f from Subtype.ext (Subtype.ext u)]
  · contradiction
  · exact (bud_unreal c k (.inr z.val) eq.symm).elim
  · contradiction
  · exact congrArg (inr ∘ inr) (Subtype.ext (unitRow_inj eq))

theorem outside_clear (c : Contacts h t j ps) {D : Finset (Fin r)} (sub : D ⊆ Z)
    (e : Outside (counts s Z t j Q) ↥D) (i : ↥(maxima s Z t j)) :
    outsideName c Q D e ∉ i.val := by
  have m := (mem_filter.mp i.property).1
  rcases e with k|⟨p,b⟩|z
  · exact (bud_external c k).2 _ m (mem_filter.mp i.property).2
  · exact fun u => p.val.property i ((c.src.real_complete m _ b).mp u)
  · exact c.src.singleton_outside m _ (sub z.property)

theorem Frame.outside_mem (f : Frame h t j ps v W a L S) (c : Contacts h t j ps)
    (eq : touched s v = Q) (e : Outside (counts s Z t j Q) ↥(Z \ W)) :
    outsideName c Q (Z \ W) e ∈ L.vertices := by
  rw [f.vertex,mem_union,region,mem_band,eq]
  rcases e with k|⟨p,b⟩|z
  · exact .inl (.inr (bud_external c k).1)
  · exact .inl (.inl ⟨_,(free_iff _).mp p.property,b,rfl⟩)
  · exact .inr (mem_image_of_mem _ z.property)

theorem Frame.outside_all (f : Frame h t j ps v W a L S) (c : Contacts h t j ps)
    (eq : touched s v = Q) {z} (m : z ∈ L.vertices)
    (out : ∀ i : ↥(maxima s Z t j), z ∉ i.val) :
    ∃ e, outsideName c Q (Z \ W) e = z := by
  rw [f.vertex,mem_union,region,mem_band,eq,mem_image] at m
  rcases m with ((⟨e,he,b,rfl⟩|aux)|⟨z,hz,rfl⟩)
  · let i : Stray s Z t j := ⟨e,fun i hm =>
      out i ((c.src.real_complete (mem_filter.mp i.property).1 e b).mpr hm)⟩
    exact ⟨.inr (.inl (⟨i,(free_iff i).mpr he⟩,b)),rfl⟩
  · obtain ⟨H,m,top,b⟩ := c.reduced_external_buds.characterization.mp
      ⟨aux,fun H m top => out ⟨H,mem_filter.mpr ⟨m,top⟩⟩⟩
    let i : ↥(maxima s Z t j) := ⟨H,mem_filter.mpr ⟨m,top⟩⟩
    exact ⟨inl i,(c.reduced_external_buds.unique_boundary m).unique (bud_spec c i) b⟩
  · exact ⟨.inr (.inr ⟨z,hz⟩),rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem names_injective : Function.Injective (Sum.elim L.row L.col) := by
  rintro (i|i) (k|k) eq
  · exact congrArg inl (L.row_injective eq)
  · exact (L.disjoint _ _ eq).elim
  · exact (L.disjoint _ _ eq.symm).elim
  · exact congrArg inr (L.col_injective eq)

omit [DecidableEq I] in
theorem named_iff {z} : z ∈ L.vertices ↔ ∃ i, Sum.elim L.row L.col i = z := by
  simp [Frozen.Selection.vertices,Sum.exists]

theorem Frame.outside_index (f : Frame h t j ps v W a L S) (c : Contacts h t j ps)
    (eq : touched s v = Q) :
    ∃ e : Outside (counts s Z t j Q) ↥(Z \ W) ≃ Ext (outerGate s Z t j v) L.row L.col,
      ∀ k, Sum.elim L.row L.col (e k).val = outsideName c Q (Z \ W) k := by
  choose p hp using fun k => named_iff.mp (f.outside_mem c eq k)
  let e : Outside (counts s Z t j Q) ↥(Z \ W) → Ext (outerGate s Z t j v) L.row L.col :=
    fun k => ⟨p k,fun i => by rw [hp];exact outside_clear c sdiff_subset k i⟩
  have bij : Function.Bijective e := by
    constructor
    · intro k l eql
      apply name_inj c Q (Z \ W)
      rw [← hp,← hp]
      exact congrArg (fun z => Sum.elim L.row L.col z.val) eql
    · intro x
      obtain ⟨k,hk⟩ := f.outside_all c eq (named_iff.mpr ⟨x.val,rfl⟩) x.property
      exact ⟨k,Subtype.ext (names_injective ((hp k).trans hk))⟩
  exact ⟨Equiv.ofBijective _ bij,hp⟩

end UMP.HI.PhaseLink.Reduced
