import UMP.HIReducedTipEmpty

/-! # Boundary support of the projected cofactor of a dormant maximal cut -/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 512
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open UMP.Shell.Contact UMP.Shell.Border

variable {F : Type} [Field F] {n r N j a : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {x y : Node n r N} {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {I : Type} [Fintype I] [DecidableEq I]
    {L : Frozen.Selection (Node n r N) I} {B : Support (Node n r N)}
    {i : ↥(maxima s Z t j)}

def DormantCut (s v : UMP.Selection n) (H : Finset (Node n r N)) : Prop :=
  ∀ e ∈ touched s v, ∀ d, Sum.inl (e,d) ∉ H

theorem Frame.auxiliary (f : Frame h t j ps v W a L B)
    (sleep : DormantCut s v i.val) (mem : x ∈ L.vertices) (inside : x ∈ i.val) :
    ∃ e ∈ keptPairs s Z t j, x = e.1 ∨ x = e.2 := by
  rw [f.vertex,mem_union,region,mem_band] at mem
  rcases mem with (⟨e,m,d,rfl⟩|dummy)|root
  · exact (sleep e m d inside).elim
  · exact dummy
  · rw [← f.singles] at root
    exact (f.adm.outside _ (mem_filter.mp i.property).1 _ root inside).elim

theorem Frame.aux_mem (f : Frame h t j ps v W a L B)
    {e} (he : e ∈ keptPairs s Z t j) : e.1 ∈ L.vertices := by
  rw [f.vertex,mem_union,region,mem_band]
  exact .inl (.inr ⟨e,he,.inl rfl⟩)

theorem Contacts.masked_separate (c : Contacts h t j ps) (v : UMP.Selection n)
    {e f} (he : e ∈ keptPairs s Z t j) (hf : f ∈ keptPairs s Z t j) :
    ¬Adj (masked s Z t j ps v) e.1 f.1 := by
  have less : Protect (cuts s Z t j) (keptPairs s Z t j) (masked s Z t j ps v) := by
    apply c.tight.restrict (Subset.refl _)
    intro x y nz eq
    simp [masked,eq] at nz
  exact less.separate _ he _ hf

theorem Frame.tip_slot (f : Frame h t j ps v W a L B)
    (c : Contacts h t j ps)
    (bal : ∀ i, (outerGate s Z t j v i).Balanced L.row L.col)
    {e} (he : e ∈ keptPairs s Z t j) (inside : e.2 ∈ i.val)
    {k} (same : e.2 = largeName (L := L) bal i k) :
    ∃ q, e.1 = smallName (G := outerGate s Z t j v) (L := L) i q := by
  have mem := c.reduced_external_buds.bud_inside (mem_filter.mp i.property).1 he inside
  rcases covered_name (L := L) bal i (f.aux_mem he) mem with ⟨p,eq⟩|⟨p,eq⟩
  · have bi : Bipartite (setup s Z N).base (tightTable s Z t j ps) := by
      intro a b nz
      apply f.src.bi a b
      intro zero
      simp [tightTable,Chart.keepTight,zero] at nz
    have ne := bi.flip (f.src.own he)
    rw [← eq,same,large_side (L := L) bal i f.rows f.cols,
      large_side (L := L) bal i f.rows f.cols] at ne
    exact (ne rfl).elim
  · exact ⟨p,eq.symm⟩

theorem Frame.dormant_cofactor (f : Frame h t j ps v W a L B)
    (c : Contacts h t j ps)
    (bal : ∀ i, (outerGate s Z t j v i).Balanced L.row L.col)
    (sleep : DormantCut s v i.val)
    {z} (nz : cofactor (Cuts.internal (outerGate s Z t j v) L.row L.col bal
      (L.minor (masked s Z t j ps v)) i) z ≠ 0) :
    IsTip (keptPairs s Z t j) (largeName (L := L) bal i z) := by
  refine cofactor_support (v := smallName (G := outerGate s Z t j v) (L := L) i)
    (large_inj (L := L) bal i) ?_ ?_ ?_ z nz
  · exact fun e he q hq => c.walls.tipUnique _ (mem_filter.mp he).1 _ (mem_filter.mp hq).1
  · intro k out
    have m := large_in (L := L) bal i k
    obtain ⟨e,he,eq⟩ := f.auxiliary sleep (large_mem (L := L) bal i k) m
    have bud := (eq.resolve_left fun l => out ⟨e,he,l.symm⟩).symm
    exact ⟨e,he,bud,f.tip_slot c bal he (i := i) (bud.symm ▸ m) bud⟩
  · rintro k q ⟨e,he,l⟩ ⟨d,hd,r⟩
    by_contra nonzero
    have edge := internal_ne (L := L) bal i nonzero
    rw [← l,← r] at edge
    exact c.masked_separate v he hd edge

theorem Frame.dormant_tip (f : Frame h t j ps v W a L B)
    (c : Contacts h t j ps)
    (bal : ∀ i, (outerGate s Z t j v i).Balanced L.row L.col)
    (sleep : DormantCut s v i.val)
    (l : List (Gate (Node n r N))) {z}
    (nz : UMP.Shell.Border.visible
      (Cuts.internal (outerGate s Z t j v) L.row L.col bal (L.minor (masked s Z t j ps v)) i)
      (Cuts.retain bal l (visible s Z t j) i) z ≠ 0) :
    ∃ e ∈ keptPairs s Z t j, e.1 ∈ i.val ∧ e.2 ∉ i.val ∧
      e.1 = largeName (L := L) bal i z := by
  unfold UMP.Shell.Border.visible UMP.Shell.Border.project at nz
  split at nz
  · rename_i pass
    obtain ⟨e,he,eq⟩ := f.dormant_cofactor c bal sleep nz
    have ok : visible s Z t j (largeName (L := L) bal i z) = true :=
      (Bool.and_eq_true_iff.mp pass).2
    rw [visible,decide_eq_true_eq] at ok
    have inside := large_in (L := L) bal i z
    exact ⟨e,he,eq.symm ▸ inside,ok _ i.property inside e he eq,eq⟩
  · contradiction

end UMP.HI.PhaseLink.Reduced
