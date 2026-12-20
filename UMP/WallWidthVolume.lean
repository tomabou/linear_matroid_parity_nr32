import UMP.WallWidthTable
import UMP.WallRecordTable
import UMP.WallSkip

/-!
# Table lengths and stored witnesses over the full positive family

The same cached rows pay for each child's ladder and for the parent
table containing it. The local deadline controls the number of real
identifiers in each saved support. These are counts of entries, not
an instruction bound for generating a row.
-/

namespace UMP.HI.PhaseLink.Reduced.Static
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Records
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Wall n r N} {row : ℕ → Entry n r N F}
    {prev : Cache n r N F} {step : Step n r N F}

theorem Records.capacity_split (c : Contacts h t j ps) (H : Wall n r N) :
    capacity H = (directIds s Z t j H).card + ∑ K ∈ wallKids s Z t j H, capacity K := by
  let X := localSupport univ H
  let K := wallKids s Z t j H
  have eq (i : ↥K) : localSupport X i.val = localSupport univ i.val := by
    ext e
    constructor
    · intro m
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
    · intro m
      exact mem_filter.mpr ⟨localSupport_mono _ (kid_data i).2.1 m,(mem_filter.mp m).2⟩
  have count := c.src.splice_count (H := H) (Q := fun i => localSupport X i.val)
    X (fun _ => filter_subset_filter _ (subset_univ _)) univ
  rw [splice,splice_self] at count
  simp only [inter_univ,eq] at count
  rw [← sum_coe_sort K capacity]
  exact count

theorem Records.table_length (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) :
    (table s Z t j H prev).length =
      (directIds s Z t j H).card + ∑ C ∈ wallKids s Z t j H, (ladder C (prev C)).length := by
  obtain ⟨eq,nd,_⟩ := schedule_spec (wallKids s Z t j H)
  simp only [table,allChildren,List.length_append,List.length_map,Finset.length_sort,
    List.length_flatMap]
  rw [← List.sum_toFinset _ nd,eq]

variable [DecidableEq F] {k : ℕ} {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}

/-- A parent table holds the direct pairs and the materialized options
of its own children, including every required zero option. -/
theorem ChildrenOK.table_length_le (ok : ChildrenOK s Z t j ps H prev)
    (c : Contacts h t j ps) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) :
    (table s Z t j H prev).length ≤ 5 * capacity H := by
  rw [table_length,capacity_split c H,mul_add,mul_sum]
  refine Nat.add_le_add (by omega) (sum_le_sum ?_)
  intro C m
  have ch := (c.src.wallKids_child cut).mp m
  exact (ok C ch).ladder_length_le c good bound hit ch.1

/-- The last occupied layer is within every component of the cutoff,
even when the solver did not explicitly apply it. -/
theorem CorrectAt.last_le_limit (ok : CorrectAt s Z t j ps H row)
    (c : Contacts h t j ps) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) : last H row ≤ limit s Z t j H := by
  by_cases pos : 0 < last H row
  · let a : Fin (row (last H row)).ids.length := ⟨0,List.length_pos_iff.mpr (last_nonempty pos)⟩
    let R := (row (last H row)).ids.get a
    have valid := ok _ pos (last_le H row)
    obtain ⟨sub,num⟩ := valid.actual R (List.get_mem _ a)
    have nz : localColumn s Z t j ps H R ≠ 0 :=
      (valid.basis (Named.localTest_iff s Z t j ps H)).independent.ne_zero a
    simpa only [localSupport_of_subset sub,num] using limit_of_nonzero c good bound hit cut nz
  · omega

def Records.supportSize (H : Wall n r N) (row : ℕ → Entry n r N F) :=
  ((ladder H row).map fun p => (p.2.getD ∅).card).sum

def Records.tableSize (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) :=
  ((table s Z t j H prev).map fun p => (p.support.getD ∅).card).sum

omit [DecidableEq F] in
theorem CorrectAt.support_le (ok : CorrectAt s Z t j ps H row)
    {i : ℕ} {p : Option (UMP.Selection n)} (m : (i,p) ∈ ladder H row) :
    (p.getD ∅).card ≤ last H row := by
  obtain ⟨lo,hi,op⟩ := mem_ladder.mp m
  cases p with
  | none => simp
  | some R =>
    obtain ⟨_,num⟩ := (ok i lo (hi.trans (last_le H row))).actual _ (mem_options.mp op)
    exact num.symm ▸ hi

theorem CorrectAt.supportSize_le (ok : CorrectAt s Z t j ps H row)
    (c : Contacts h t j ps) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) :
    supportSize H row ≤ (ladder H row).length * (2*t.tick H + 1) := by
  have top := (ok.last_le_limit c good bound hit cut).trans (limit_clock c good bound hit cut)
  have le := List.sum_le_length_nsmul
    ((ladder H row).map fun p => (p.2.getD ∅).card) (2*t.tick H+1) (by
      intro v mv
      obtain ⟨⟨i,p⟩,m,rfl⟩ := List.mem_map.mp mv
      exact (ok.support_le m).trans top)
  simpa only [supportSize,List.length_map,smul_eq_mul] using le

theorem ChildrenOK.tableSize_le (ok : ChildrenOK s Z t j ps H prev)
    (c : Contacts h t j ps) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) :
    tableSize s Z t j H prev ≤ (table s Z t j H prev).length * (2*t.tick H+1) := by
  have le := List.sum_le_length_nsmul
    ((table s Z t j H prev).map fun p => (p.support.getD ∅).card) (2*t.tick H+1) (by
      intro v mv
      obtain ⟨p,m,rfl⟩ := List.mem_map.mp mv
      rcases (mem_table c cut).mp m with ⟨e,_,rfl⟩|⟨C,ch,i,a,mem,rfl⟩
      · simp [direct]
      · have st := ok C ch
        have sz := (st.support_le mem).trans ((st.last_le_limit c good bound hit ch.1).trans
          (limit_clock c good bound hit ch.1))
        have := logged_tick_strict h good bound hit ch.1 cut ch.2.1
        exact sz.trans (by omega))
  simpa only [tableSize,List.length_map,smul_eq_mul] using le

/-- Counts for one concrete cache. The first two count options and
table rows. The last two count the real identifiers those rows reference,
including repetitions. They do not charge for finding a support. -/
def StorageBound (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (prev : Cache n r N F) :=
  (∑ H ∈ cuts s Z t j, (ladder H (prev H)).length) ≤ 5 * (n*j) ∧
  (∑ H ∈ cuts s Z t j, (table s Z t j H prev).length) ≤ 5 * (n*j) ∧
  (∑ H ∈ cuts s Z t j, supportSize H (prev H)) ≤ 5 * (n*j^2) ∧
  (∑ H ∈ cuts s Z t j, tableSize s Z t j H prev) ≤ 5 * (n*j^2)

theorem cache_storage (c : Contacts h t j ps) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (ok : ∀ H ∈ cuts s Z t j, CorrectAt s Z t j ps H (prev H)) :
    StorageBound s Z t j prev := by
  have child (H) : ChildrenOK s Z t j ps H prev := fun C ch => ok C ch.1
  have lin : (∑ H ∈ cuts s Z t j, 5 * capacity H) ≤ 5 * (n*j) := by
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (logged_total_volume h good bound hit)
  have sq : (∑ H ∈ cuts s Z t j, 5 * capacity H * (2*t.tick H+1)) ≤ 5 * (n*j^2) := by
    simp_rw [mul_assoc 5]
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (logged_square_volume h good bound hit)
  have l (H) (m : H ∈ cuts s Z t j) := (ok H m).ladder_length_le c good bound hit m
  have u (H) (m : H ∈ cuts s Z t j) := (child H).table_length_le c good bound hit m
  exact ⟨(sum_le_sum l).trans lin,(sum_le_sum u).trans lin,
    (sum_le_sum (fun H m => ((ok H m).supportSize_le c good bound hit m).trans
      (Nat.mul_le_mul_right _ (l H m)))).trans sq,
    (sum_le_sum (fun H m => ((child H).tableSize_le c good bound hit m).trans
      (Nat.mul_le_mul_right _ (u H m)))).trans sq⟩

theorem CorrectStep.storage (ok : CorrectStep s Z t j ps step)
    (c : Contacts h t j ps) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y) :
    StorageBound s Z t j (build step (scheduleWalls (cuts s Z t j))).1 :=
  cache_storage c good bound hit ok.all

theorem WithinLimit.storage (ok : WithinLimit s Z t j ps step)
    (c : Contacts h t j ps) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y) :
    StorageBound s Z t j (compact s Z t j step (scheduleWalls (cuts s Z t j))).1 := by
  rw [compact_eq]
  exact (ok.correct c good bound hit).storage c good bound hit

end UMP.HI.PhaseLink.Reduced.Static
