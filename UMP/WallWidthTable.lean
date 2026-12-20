import UMP.WallWidthLive

/-!
# Physical record lists and their sides

The parity filter used by contactList agrees with the side of every
nonzero numerical entry in a stored column. The full ladder also pays for
all placeholders in empty layers, even though they have no external contact.
-/

namespace UMP.HI.PhaseLink.Reduced.Static
set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell Shell.ChainWidth Shell.Border Records
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Wall n r N} {q : Node n r N × Node n r N} {b : Bool}
    {row : ℕ → Entry n r N F} {i : ℕ} {z : Node n r N ⊕ Node n r N}

theorem CorrectAt.entrySide (ok : CorrectAt s Z t j ps H row) (c : Contacts h t j ps)
    (cut : H ∈ cuts s Z t j) (mq : q ∈ keptPairs s Z t j)
    (l : q.1 ∈ H) (o : q.2 ∉ H) (hi : i < capacity H) (m : P ∈ (row (i+1)).ids)
    (nz : (row (i+1)).read P z ≠ 0) (b : Bool) :
    Cuts.side z = b ↔ i%2 = tipSide s Z q.1 b := by
  have va := ok (i+1) (by omega) (by omega)
  obtain ⟨sub,num⟩ := va.actual P m
  obtain ⟨a,ray⟩ := va.ray (Named.localTest_iff s Z t j ps H) m
  have realNZ : localColumn s Z t j ps H P z ≠ 0 :=
    fun zero => nz (by rw [ray,Pi.smul_apply,zero,smul_zero])
  obtain ⟨u,_,eq,_⟩ := localColumn_support realNZ
  have side : Cuts.side z = (gate s Z t j (s ∆ P) H).b := by
    rw [eq]
    cases e : (gate s Z t j (s ∆ P) H).b <;> simp [Named.tag,Cuts.side]
  have count := c.src.below_count cut (Subset.refl H) mq l o
      (fun e => realNZ (congrFun e _)) b
  rw [localSupport_of_subset sub,num,← side] at count
  cases a : Cuts.side z <;> cases d : (setup s Z N).base q.1 <;> cases b <;>
    simp [a,d,tipSide] at count ⊢ <;> omega

/-- A saved exit is routed to precisely the list of its numerical side.
The statement uses the actual cached values including any scaling. -/
theorem CorrectAt.contactList_iff (ok : CorrectAt s Z t j ps H row) (c : Contacts h t j ps)
    (cut : H ∈ cuts s Z t j) (mq : q ∈ keptPairs s Z t j)
    (l : q.1 ∈ H) (o : q.2 ∉ H) :
    some (i,P) ∈ contactList s Z H row q b ↔
      (i,some P) ∈ ladder H row ∧ ∀ z, (row i).read P z ≠ 0 → Cuts.side z = b := by
  cases i with
  | zero =>
    simp only [contactList,List.mem_append,List.mem_flatMap,List.mem_map,mem_ladder]
    split <;> simp
  | succ i =>
    rw [mem_contactList_some,mem_ladder,mem_options]
    constructor
    · rintro ⟨hi,bit,m⟩
      exact ⟨⟨Nat.succ_pos _,hi,m⟩,fun _ nz =>
        (ok.entrySide c cut mq l o (hi.trans_le (last_le H row)) m nz b).mpr bit⟩
    · rintro ⟨⟨lo,hi,m⟩,side⟩
      have cap := hi.trans (last_le H row)
      have nonzero : (row (i+1)).read P ≠ 0 := by
        obtain ⟨a,e⟩ := List.mem_iff_get.mp m
        exact e ▸ (ok _ lo cap).independent.ne_zero a
      obtain ⟨w,nz⟩ : ∃ w, (row (i+1)).read P w ≠ 0 := by
        by_contra! all
        exact nonzero (funext all)
      exact ⟨hi,(ok.entrySide c cut mq l o cap m nz b).mp (side w nz),m⟩

theorem CorrectAt.contactList_nodup (ok : CorrectAt s Z t j ps H row)
    (q : Node n r N × Node n r N) (b : Bool) :
    (contactList s Z H row q b).Nodup := by
  let L := last H row
  let live := (List.range L).filter fun i => i%2 == tipSide s Z q.1 b
  have nd : live.Nodup := List.nodup_range.filter _
  refine List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨?_,?_⟩,?_,?_⟩
  · intro i mi
    have hi := (List.mem_range.mp (List.mem_filter.mp mi).1).trans_le (last_le H row)
    have ids : (row (i+1)).ids.Nodup := List.nodup_iff_injective_get.mpr (fun _ _ e =>
      (ok (i+1) (by omega) hi).independent.injective (congrArg (row (i+1)).read e))
    exact ids.map (fun _ _ eq => (Prod.mk.inj (Option.some.inj eq)).2)
  · apply nd.pairwise_of_forall_ne
    intro a _ d _ ne x hx hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,e⟩ := List.mem_map.mp hy
    exact ne (Nat.succ.inj (Prod.mk.inj (Option.some.inj e)).1.symm)
  · split <;> simp
  · intro a ma
    obtain ⟨i,_,mi⟩ := List.mem_flatMap.mp ma
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mi
    split <;> simp

omit [Field F] in
private theorem ladder_eq (H : Wall n r N) (row : ℕ → Entry n r N F) :
    (ladder H row).length = ∑ i ∈ range (last H row), (options row (i+1)).length := by
  simp only [ladder,List.length_flatMap,List.length_map,List.range'_eq_map_range,List.map_map,
    Function.comp_def,add_comm 1]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

private theorem both_stages (f : ℕ → ℕ) (L : ℕ) (s : UMP.Selection n)
    (Z : Finset (Fin r)) (u : Node n r N) :
    (∑ i ∈ range L, f i) = (∑ i ∈ stages (tipSide s Z u true) L, f i) +
      ∑ i ∈ stages (tipSide s Z u false) L, f i := by
  simp only [stages,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h : i%2 = 0 ∨ i%2 = 1 := by omega
  cases e : (setup s Z N).base u <;> rcases h with h|h <;> simp [h,tipSide,e]

variable [DecidableEq F] {k : ℕ} {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}

/-- Length of the actual materialized ladder, including all dummy exits. -/
theorem CorrectAt.ladder_length_le (ok : CorrectAt s Z t j ps H row)
    (c : Contacts h t j ps) (good : Stored.unpack T = fundamental h) (bound : 2*n ≤ N)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y) (cut : H ∈ cuts s Z t j) :
    (ladder H row).length ≤ 5 * capacity H := by
  obtain ⟨q,mq,l,o,_⟩ := c.reduced_external_buds.split _ cut
  have sides := ok.optionsWidth_le c good bound hit cut mq l o
  rw [ladder_eq,both_stages _ _ s Z q.1]
  refine (Nat.add_le_add (sides true) (sides false)).trans ?_
  have eq : localSupport (sideSet s true) H = localSupport univ H ∩ s := by
    simpa [sideSet] using local_meet_side univ s H
  have dif : localSupport (sideSet s false) H = localSupport univ H \ s := by
    have e : localSupport univ H ∩ (univ \ s) = localSupport univ H \ s := by ext; simp
    simpa [sideSet,e] using local_meet_side univ (univ \ s) H
  rw [eq,dif,add_comm,← mul_add,card_sdiff_add_card_inter,capacity]

end UMP.HI.PhaseLink.Reduced.Static
