import UMP.HIShellGroup
import UMP.ShellChainWidthTerm

/-!
# Signed imbalance in an actual positive cut

Real pairs contribute ±2. Each internal auxiliary pair contributes zero.
The split auxiliary pair contributes the sign of the inside tip. These
identities hold before imposing a global volume or determinant condition.
-/
namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open scoped symmDiff
variable {F : Type} [Field F] {n r N j : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z} {H : Finset (Node n r N)}

open Shell.ChainWidth

theorem Source.aux_opposite (src : Source h t j ps) {e} (m : e ∈ keptPairs s Z t j) :
    (setup s Z N).base e.1 ≠ (setup s Z N).base e.2 := by
  obtain ⟨p,hp,eq⟩ := mem_pairs.mp (src.kept.symm ▸ m)
  have adj := reverse_own src.retained_reverse hp
  rw [eq] at adj
  rcases adj with a|a
  · obtain ⟨l,r⟩ := src.bi _ _ a
    rw [l,r]; decide
  · obtain ⟨l,r⟩ := src.bi _ _ a
    rw [l,r]; decide

private theorem contribution {V : Type} [DecidableEq V] [Fintype V]
    (W : Support V) (b : V → Bool) (J : Finset V)
    (hc : W.Covers) (out : ∀ x ∈ W.singles, x ∉ J) :
    Chart.excess b W.vertices J =
      endpointSum W.real (signed b J) + endpointSum W.dummy (signed b J) := by
  have eq : Chart.excess b W.vertices J = ∑ x ∈ W.vertices, signed b J x := by
    apply sum_congr rfl
    intro x _
    cases h : b x <;> simp [signed,bit,h]
  rw [eq,← sum_hit W.vertices]
  simp_rw [← show ∀ x, hit W.singles x + degree W.real x + degree W.dummy x =
    hit W.vertices x from hc,add_mul]
  rw [sum_add_distrib,sum_add_distrib,sum_hit,sum_degree,sum_degree]
  have zero : ∑ x ∈ W.singles, signed b J x = 0 :=
    sum_eq_zero fun x m => by simp [signed,Frozen.hit,out x m]
  rw [zero,zero_add]

theorem Source.region_excess (src : Source h t j ps)
    (m : H ∈ cuts s Z t j) {e} (me : e ∈ keptPairs s Z t j) (left : e.1 ∈ H)
    (right : e.2 ∉ H) (v : UMP.Selection n) :
    let b := (setup s Z N).base
    let R := (touched s v).image (realPair (r := r) (a := N+1))
    Chart.excess b (region s Z t j v) H =
      4 * ((Shell.ChainWidth.side b H R).card : ℤ) - 2 * ((Frozen.interior H R).card : ℤ) +
      (2 * ((b e.1).toNat : ℤ) - 1) := by
  intro b R
  have lab := src.pool_labels v
  have out := lab.outside _ (mem_filter.mp m).1
  have eq : Chart.excess b (region s Z t j v) H =
      Chart.excess b (pool s Z t j v).vertices H := by
    apply sum_subset subset_union_left
    intro x mem no
    have outside := out _ ((mem_union.mp mem).resolve_left no)
    simp [Frozen.hit,outside]
  have sameSide : ∀ q ∈ R, b q.1 = b q.2 := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    rfl
  have whole : ∀ q ∈ R, ¬Cross H q := fun q hq cr =>
    cr (lab.complete H (mem_filter.mp m).1 q hq)
  have aux : ∀ q ∈ Frozen.interior H (keptPairs s Z t j), b q.1 ≠ b q.2 :=
    fun q hq => src.aux_opposite (mem_filter.mp hq).1
  rw [eq,contribution _ _ _ (src.pool_cover v) out]
  change endpointSum R _ + endpointSum (keptPairs s Z t j) _ = _
  rw [Shell.ChainWidth.same sameSide whole,Shell.ChainWidth.opposite aux (src.dummy_labels.1 H m).boundary_one me
    (fun cr => right (cr.mp left))]
  cases he : b e.1 <;> simp [exposed,left,bit,he]

theorem Source.tip_side (src : Source h t j ps) (i : ↥(maxima s Z t j)) {e}
    (me : e ∈ keptPairs s Z t j) (left : e.1 ∈ i.val) (right : e.2 ∉ i.val) :
    tipBit s Z t j (.inl i) = ((setup s Z N).base e.1).toNat := by
  have ex := src.region_excess (mem_filter.mp i.property).1 me left right s
  simp [touched,Shell.ChainWidth.side,Frozen.interior] at ex
  simp only [tipBit,outerGate,gate,ex]
  cases (setup s Z N).base e.1 <;> decide

theorem bud_side (c : Contacts h t j ps) (i : ShellGroup s Z t j) :
    ((setup s Z N).base (bud c i)).toNat = 1 - tipBit s Z t j i := by
  rcases i with i|e
  · obtain ⟨p,m,l,r,eq⟩ := bud_spec c i
    rw [eq,c.src.tip_side i m l r]
    have ne := c.src.aux_opposite m
    cases h₁ : (setup s Z N).base p.1 <;> cases h₂ : (setup s Z N).base p.2 <;>
      simp [h₁,h₂] at ne ⊢
  · change (decide (e.val ∈ s)).toNat = 1 - (1 - (decide (e.val ∈ s)).toNat)
    cases decide (e.val ∈ s) <;> decide

theorem Source.internal_real (src : Source h t j ps)
    (i : ↥(maxima s Z t j)) {P : UMP.Selection n}
    (sub : P ⊆ Face.Stair.block (groupOf s Z t j) (.inl i)) :
    Frozen.interior i.val ((touched s (s ∆ P)).image realPair) = P.image realPair := by
  have eq : touched s (s ∆ P) = P := symmDiff_symmDiff_cancel_left _ _
  rw [eq,Frozen.interior,filter_eq_self]
  intro p m
  obtain ⟨e,me,rfl⟩ := mem_image.mp m
  have inside := (src.group_iff e i).mp (mem_filter.mp (sub me)).2
  exact ⟨inside,(src.real_complete (mem_filter.mp i.property).1 e true).mpr inside⟩

theorem Source.local_excess (src : Source h t j ps)
    (i : ↥(maxima s Z t j)) {P : UMP.Selection n}
    (sub : P ⊆ Face.Stair.block (groupOf s Z t j) (.inl i)) :
    Chart.excess (setup s Z N).base (region s Z t j (s ∆ P)) i.val =
      4 * ((P ∩ s).card : ℤ) - 2 * (P.card : ℤ) +
        (2 * (tipBit s Z t j (.inl i) : ℤ) - 1) := by
  have m := (mem_filter.mp i.property).1
  obtain ⟨e,me,l,out,_⟩ := src.dummy_labels.1 i.val m
  rw [src.region_excess m me l out,src.tip_side i me l out]
  have equal : (P.image (realPair (r := r) (a := N+1))).filter
      (fun q => (setup s Z N).base q.1 = true) = (P ∩ s).image realPair := by
    rw [filter_image]
    congr 1
    ext x
    simp [realPair,setup]
  simp only [Shell.ChainWidth.side,src.internal_real i sub,equal,
    card_image_of_injective _ realPair_inj]

end UMP.HI.PhaseLink.Reduced
