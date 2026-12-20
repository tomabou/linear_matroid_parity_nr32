import UMP.HIWallSchedule

/-! Finite unit-step choices read only the cached lists of supports. A zero
placeholder fills each gap up to the last occupied length. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Records
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open scoped symmDiff
variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {row : ℕ → Entry n r N F} {k : ℕ}
    {q : Node n r N × Node n r N}

variable (H row) in
def last : ℕ :=
  ((Icc 1 (capacity H)).filter fun i => (row i).ids ≠ []).sup id

omit [Field F] in
theorem last_le (H : Wall n r N) (row : ℕ → Entry n r N F) :
    last H row ≤ capacity H :=
  Finset.sup_le fun _ m => (mem_Icc.mp (mem_filter.mp m).1).2

omit [Field F] in
theorem le_last (pos : 0 < k) (cap : k ≤ capacity H) (ne : (row k).ids ≠ []) :
    k ≤ last H row :=
  le_sup (f := id) (mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,cap⟩,ne⟩)

omit [Field F] in
theorem last_nonempty (pos : 0 < last H row) : (row (last H row)).ids ≠ [] := by
  by_contra e
  suffices last H row ≤ last H row - 1 by omega
  refine Finset.sup_le ?_
  intro i mi
  obtain ⟨hi,ne⟩ := mem_filter.mp mi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  have le := le_last lo up ne
  have lt : i ≠ last H row := fun eq => ne (eq.symm ▸ e)
  exact Nat.le_sub_one_of_lt (lt_of_le_of_ne le lt)

variable (row k) in
def options : List (Option (UMP.Selection n)) :=
  if (row k).ids = [] then [none] else (row k).ids.map some

omit [Field F] in
theorem mem_options : some P ∈ options row k ↔ P ∈ (row k).ids := by
  unfold options
  split <;> simp_all

omit [Field F] in
theorem gap : none ∈ options row k ↔ (row k).ids = [] := by
  unfold options
  split <;> simp_all

omit [Field F] in
theorem options_length_le (row : ℕ → Entry n r N F) (k : ℕ) :
    (options row k).length ≤ (row k).ids.length + 1 := by
  unfold options
  split <;> simp

theorem options_nodup (prev : CorrectAt s Z t j ps H row)
    (lo : 0 < k) (hi : k ≤ capacity H) : (options row k).Nodup := by
  unfold options
  split
  · simp
  apply List.Nodup.map (fun _ _ e => Option.some.inj e)
  exact List.nodup_iff_injective_get.mpr (fun _ _ e =>
    (prev k lo hi).independent.injective (congrArg (row k).read e))

variable (H row) in
def ladder : List (ℕ × Option (UMP.Selection n)) :=
  (List.range' 1 (last H row)).flatMap fun i => (options row i).map (Prod.mk i)

omit [Field F] in
theorem mem_ladder {a : Option (UMP.Selection n)} :
    (k,a) ∈ ladder H row ↔ 0 < k ∧ k ≤ last H row ∧ a ∈ options row k := by
  simp only [ladder,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨i,m,b,v,rfl,rfl⟩
    obtain ⟨p,lt,rfl⟩ := List.mem_range'.mp m
    exact ⟨by omega,by omega,v⟩
  · rintro ⟨lo,hi,m⟩
    exact ⟨k,List.mem_range'.mpr ⟨k-1,by omega,by omega⟩,a,m,rfl,rfl⟩

omit [Field F] in
theorem ladder_complete (lo : 0 < k) (hi : k ≤ capacity H) (m : P ∈ (row k).ids) :
    (k,some P) ∈ ladder H row :=
  mem_ladder.mpr ⟨lo, le_last lo hi (List.ne_nil_of_mem m), mem_options.mpr m⟩

theorem ladder_nodup (prev : CorrectAt s Z t j ps H row) : (ladder H row).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i mi
    obtain ⟨p,lt,rfl⟩ := List.mem_range'.mp mi
    have cap := last_le H row
    exact (options_nodup prev (by omega) (by omega)).map (fun _ _ e => (Prod.mk.inj e).2)
  · apply (List.nodup_range' 1).pairwise_of_forall_ne
    intro a _ b _ ne x hx hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,e⟩ := List.mem_map.mp hy
    exact ne (Prod.mk.inj e).1.symm

end UMP.HI.PhaseLink.Reduced.Static.Records
