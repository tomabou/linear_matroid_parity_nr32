import UMP.HIWallRead

/-! # Candidate retained tips for a reverse pivot

Except for the tip of a bud itself, a possible neighbour must have
a separating positive cut containing the bud being inspected. Two
different retained pairs have distinct separating cuts. Positive cuts
through one fixed vertex have distinct registration ticks below j,
since each positive weight is the gap to the next containing cut.
-/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Frozen Augment Peel Reverse

variable {F : Type} [Field F] {n r N j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {e : Node n r N × Node n r N} {v : Node n r N}
    {H K : Finset (Node n r N)}

def undoPairs (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (v : Node n r N) :=
  (keptPairs s Z t j).filter fun q =>
    q.2 = v ∨ ∀ C ∈ cuts s Z t j, q.1 ∈ C → v ∈ C

private def numbered {X : Type} (f : X → ℕ) (inj : Function.Injective f) (S : Finset X) :=
  let := LinearOrder.lift' f inj
  S.sort (· ≤ ·)

private theorem numbered_spec {X : Type} (f : X → ℕ) (inj : Function.Injective f)
    (S : Finset X) :
    (∀ x, x ∈ numbered f inj S ↔ x ∈ S) ∧ (numbered f inj S).Nodup ∧
      (numbered f inj S).length = S.card := by
  let := LinearOrder.lift' f inj
  exact ⟨fun _ => mem_sort _,S.sort_nodup (· ≤ ·),S.length_sort _⟩

def undoTips (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (v : Node n r N) : List (Node n r N) :=
  numbered wallID wallID_inj ((undoPairs s Z t j v).image Prod.fst)

omit [Field F] in
theorem mem_undoTips (m : e ∈ keptPairs s Z t j)
    (test : e.2 = v ∨ ∀ H ∈ cuts s Z t j, e.1 ∈ H → v ∈ H) :
    e.1 ∈ undoTips s Z t j v := by
  unfold undoTips
  have me : e ∈ undoPairs s Z t j v := mem_filter.mpr ⟨m,test⟩
  exact ((numbered_spec _ wallID_inj _).1 _).mpr (mem_image_of_mem _ me)

omit [Field F] in
theorem undoTips_nodup (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (v : Node n r N) : (undoTips s Z t j v).Nodup := by
  unfold undoTips
  exact (numbered_spec _ wallID_inj _).2.1

omit [Field F] in
theorem cut_tick_lt (m : H ∈ cuts s Z t j) : t.tick H < j := by
  let f := (setup s Z N).view t
  have lt : 0 < (f.nextTick j H : ℤ) - t.tick H := (mem_filter.mp m).2
  have upper : f.nextTick j H ≤ j :=
    min'_le (f.above j H) j (mem_insert_self _ _)
  omega

omit [Field F] in
theorem cut_tick_strict (m : H ∈ cuts s Z t j) (k : K ∈ cuts s Z t j)
    (inc : H ⊂ K) : t.tick H < t.tick K := by
  let f := (setup s Z N).view t
  have lt : 0 < (f.nextTick j H : ℤ) - t.tick H := (mem_filter.mp m).2
  have upper : f.nextTick j H ≤ t.tick K :=
    min'_le (f.above j H) (f.tick K) (mem_insert_of_mem
      (mem_image_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp k).1,inc⟩)))
  omega

theorem Source.cut_tick_eq (src : Source h t j ps)
    (m : H ∈ cuts s Z t j) (k : K ∈ cuts s Z t j)
    (p : v ∈ H) (q : v ∈ K) (eq : t.tick H = t.tick K) : H = K := by
  by_contra ne
  rcases src.lam H m K k v p q with sub|sub
  · exact (cut_tick_strict m k (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)).ne eq
  · exact (cut_tick_strict k m (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm ne⟩)).ne eq.symm

theorem Contacts.undo_sharp (a : Contacts h t j ps) (v : Node n r N) :
    (undoTips s Z t j v).length ≤ j + 1 := by
  let B := a.reduced_external_buds
  let P := undoPairs s Z t j v
  have witness (q) (m : q ∈ P) : ∃ C ∈ cuts s Z t j, Cross C q ∧ (q.2 ≠ v → v ∈ C) := by
    obtain ⟨mq,test⟩ := mem_filter.mp m
    obtain ⟨C,mc,cross⟩ := B.useful q mq
    refine ⟨C,mc,cross,fun ne => (test.resolve_left ne) C mc ?_⟩
    exact by_contra fun no => cross ⟨fun l => (no l).elim,B.bud_inside mc mq⟩
  choose! W hw using witness
  let key := fun q : Node n r N × Node n r N => if q.2 = v then j else t.tick (W q)
  unfold undoTips
  rw [(numbered_spec _ wallID_inj _).2.2]
  apply card_image_le.trans
  rw [← card_range (j+1)]
  refine card_le_card_of_injOn key ?_ ?_
  · intro q m
    have lt := cut_tick_lt (hw q m).1
    apply mem_range.mpr
    unfold key
    split <;> omega
  intro q mq r mr eq
  have x := (mem_filter.mp mq).1
  have y := (mem_filter.mp mr).1
  obtain ⟨l,c,u⟩ := hw q mq
  obtain ⟨k,d,w⟩ := hw r mr
  unfold key at eq
  split at eq <;> split at eq
  · next p t => exact B.unique q x r y (p.trans t.symm)
  · exact ((cut_tick_lt k).ne eq.symm).elim
  · exact ((cut_tick_lt l).ne eq).elim
  · next p f =>
    have same := a.src.cut_tick_eq l k (u p) (w f) eq
    rw [←same] at d
    exact (B.unique_split l).unique ⟨x,c⟩ ⟨y,d⟩

theorem Contacts.undo_length (a : Contacts h t j ps) (v : Node n r N) :
    (undoTips s Z t j v).length ≤ j + 2 :=
  (a.undo_sharp v).trans (Nat.le_succ _)

end UMP.HI.PhaseLink.Reduced
