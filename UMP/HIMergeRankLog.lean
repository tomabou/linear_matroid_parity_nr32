import UMP.HIMergeSolver

/-!
# Partition the actual carried solver's pair tests by the remaining deficit

The meter is only an observation of the recursive trace. The solver
does not run a second search or compute the length statistics.
-/

namespace UMP.Cost
open Finset

theorem short_card_sqrt (r : ℕ) : (short r).card ≤ r.sqrt := by
  have sub : short r ⊆ Icc 1 r.sqrt := by
    intro d m
    obtain ⟨idx,_,lt⟩ := mem_filter.mp m
    exact mem_Icc.mpr ⟨(mem_Icc.mp idx).1,Nat.le_sqrt.mpr lt.le⟩
  simpa [Nat.card_Icc] using card_le_card sub

theorem tail_card_sqrt {r : ℕ} {len : ℕ → ℕ} (h : Deficit r len) :
    (tail r len).card ≤ r.sqrt := by
  have sub : tail r len ⊆ Icc 1 r.sqrt := by
    intro q m
    obtain ⟨idx,large⟩ := mem_filter.mp m
    obtain ⟨lo,hi⟩ := mem_Icc.mp idx
    have small := h q idx
    have pos : 0 < len q := by
      by_contra! e
      rw [show len q = 0 from by omega,Nat.zero_mul] at large
      omega
    have le := Nat.le_of_mul_le_mul_right (small.trans large) pos
    exact mem_Icc.mpr ⟨lo,Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ le).trans small)⟩
  simpa [Nat.card_Icc] using card_le_card sub

theorem searchBudget_sqrt {r : ℕ} {len : ℕ → ℕ} (h : Deficit r len) :
    searchBudget r len ≤ 1 + 2 * (r.sqrt : ℝ) := by
  have nat : 1 + (short r).card + (tail r len).card ≤ 1 + 2 * r.sqrt := by
    have := short_card_sqrt r
    have := tail_card_sqrt h
    omega
  unfold searchBudget
  exact_mod_cast nat

end UMP.Cost

namespace UMP.HI.Carry
open Dictionary Augment Reverse Layers Cover Finset

variable {F : Type} [Field F] [DecidableEq F] {n r f : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {T : Stored.Packed F s Z} {A : PairMatrix F r n}

theorem sweep_last (xs : List (Fin n)) (s : UMP.Selection n) (Z : Finset (Fin r))
    (T : Stored.Buffer F r n) :
    let z := Stored.sweep xs s Z T
    (s :: z.path).getLast? = some z.chosen := by
  induction xs generalizing s Z T with
  | nil => rfl
  | cons i xs ih =>
    rw [Stored.sweep]
    split
    · exact ih _ _ _
    cases UnitPhase.findPivot (Stored.read T) Z i with
    | none => exact ih _ _ _
    | some p =>
      obtain ⟨x,y⟩ := p
      dsimp only
      rw [List.getLast?_cons_cons]
      exact ih _ _ _

theorem threes_last (f : ℕ) (s : UMP.Selection n) (Z : Finset (Fin r)) (T : Stored.Packed F s Z) :
    let z := threes f s Z T
    (s :: z.path).getLast? = some z.last := by
  induction f generalizing s Z with
  | zero => rfl
  | succ f ih =>
    rw [threes]
    cases Three.next (Stored.unpack T) with
    | none => rfl
    | some p =>
      obtain ⟨u,W⟩ := p
      dsimp only
      rw [List.getLast?_cons_cons]
      exact ih _ _ _

theorem prepare_last (A : PairMatrix F r n) :
    (∅ :: (prepare A).path).getLast? = some (prepare A).last := by
  let x := Stored.firstPhase A
  let M := Stored.exchange x.chosen x.active (Stored.pack (Three.input A))
  let y := threes (r/2+1) x.chosen x.active M
  have a : (∅ :: x.path).getLast? = some x.chosen := sweep_last _ _ _ _
  have b : (x.chosen :: y.path).getLast? = some y.last := threes_last _ _ _ _
  change (∅ :: (x.path ++ y.path)).getLast? = some y.last
  obtain ⟨p,e⟩ := List.getLast?_eq_some_iff.mp a
  rw [← List.cons_append,e,List.append_assoc,List.singleton_append,
    List.getLast?_append_of_ne_nil _ (by simp),b]

/-- Successful calls are addressed in reverse order. The last negative
search has index zero. No cost is assigned to nonexistent calls. -/
def probeAt : ℕ → (s : UMP.Selection n) → (Z : Finset (Fin r)) →
    Stored.Packed F s Z → ℕ → ℕ
  | 0,_,_,_,_ => 0
  | f+1,s,Z,T,q =>
    let scan := schedule T (2*n+r) (r/2)
    match scan.1 with
    | .done _ => if q = 0 then scan.2 else 0
    | .hit t _ x y =>
      let u := project s t x y
      let W := Z \ spent (t.path x ++ t.path y)
      let M := Stored.exchange u W T
      if q = (drive f u W M).path.length + 1 then scan.2 else probeAt f u W M q

theorem probeAt_spec (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (f : ℕ) :
    let z := drive f s Z T
    let p := probeAt f s Z T
    (∀ q, p q ≤ 3*(2*n)*r) ∧ (∀ q, z.path.length < q → p q = 0) ∧
      ∑ q ∈ range (z.path.length + 1), p q = z.probes := by
  induction f generalizing s Z with
  | zero => simp [drive,probeAt]
  | succ f ih =>
    have bill := (schedule_frozen h good (Nat.le_add_right (2*n) r) (r/2)).1
    simp only [drive,probeAt]
    cases hit : (schedule T (2*n+r) (r/2)).1 with
    | done t =>
      refine ⟨fun q => ?_,fun q lt => ?_,?_⟩
      · dsimp only
        split
        · exact bill
        · exact Nat.zero_le _
      · exact ite_eq_right (Nat.ne_of_gt lt)
      · simp
    | hit t j x y =>
      obtain ⟨_,g,eq⟩ := schedule_hit h good (Nat.le_add_right (2*n) r) hit
      obtain ⟨lim,off,total⟩ := ih g eq
      dsimp only
      rw [List.length_cons]
      refine ⟨fun q => ?_,fun q lt => ?_,?_⟩
      · split
        · exact bill
        · exact lim q
      · rw [ite_eq_right lt.ne']
        exact off q (by omega)
      · rw [sum_range_succ,ite_eq_left rfl,Nat.add_comm,← total]
        congr 1
        exact sum_congr rfl fun i hi => ite_eq_right (mem_range.mp hi).ne

def tests (A : PairMatrix F r n) (q : ℕ) :=
  let x := prepare A
  probeAt (r/2+1) x.last x.active x.table q

theorem tests_spec (A : PairMatrix F r n) :
    (∀ q, tests A q ≤ 3*(2*n)*r) ∧ (∑ q ∈ range (r+1), tests A q) = (run A).probes ∧
    ∀ q, 0 < q → tests A q ≠ 0 → 5 ≤ lengths ∅ (run A).path q := by
  obtain ⟨⟨h,b⟩,ready,_⟩ := prepare_spec A
  obtain ⟨tail,_,_,_,_⟩ := drive_spec (f := r/2+1) h b (by omega)
  obtain ⟨lim,off,total⟩ := probeAt_spec h b (r/2+1)
  refine ⟨lim,?_,?_⟩
  · have cap := tail.capacity
    exact (sum_subset (range_mono (by omega)) (fun q _ no =>
      off q (Nat.le_of_not_gt (mt mem_range.mpr no)))).symm.trans total
  · intro q pos nonzero
    have le := le_of_not_gt fun gt => nonzero (off q gt)
    unfold run
    dsimp only
    rw [UMP.Route.lengths_prefix (prepare_last A) le]
    exact tail.suffix_distances ready (mem_Icc.mpr ⟨pos,le⟩)

/-- Include the terminal negative call at index zero. -/
def longProbes (A : PairMatrix F r n) : ℕ :=
  tests A 0 + ∑ q ∈ Cost.tail r (lengths ∅ (run A).path), tests A q

def atLength (A : PairMatrix F r n) (d : ℕ) : ℕ :=
  ∑ q ∈ (Icc 1 r).filter (fun q => lengths ∅ (run A).path q = d), tests A q

theorem tests_partition (A : PairMatrix F r n) :
    (run A).probes = longProbes A + ∑ d ∈ Cost.short r, atLength A d := by
  obtain ⟨_,eq,lower⟩ := tests_spec A
  have set : range (r+1) = insert 0 (Icc 1 r) := by
    ext x
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [← eq,set,sum_insert (by simp),longProbes,add_assoc]
  congr 1
  unfold atLength Cost.tail
  rw [sum_fiberwise_eq_sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  by_cases e : tests A q = 0
  · simp [e]
  have le := lower q (mem_Icc.mp hq).1 e
  by_cases hi : r ≤ lengths ∅ (run A).path q * lengths ∅ (run A).path q
  · have off : lengths ∅ (run A).path q ∉ Cost.short r :=
      fun m => hi.not_gt (mem_filter.mp m).2.2
    simp [hi,off]
  · have on : lengths ∅ (run A).path q ∈ Cost.short r := by
      have := Nat.le_mul_self (lengths ∅ (run A).path q)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,by omega⟩
    simp [hi,on]

theorem metered_split (A : PairMatrix F r n) :
    let z := run A
    let len := lengths ∅ z.path
    z.probes = longProbes A + ∑ d ∈ Cost.short r, atLength A d ∧
    longProbes A ≤ (1+(Cost.tail r len).card) * (3*(2*n)*r) ∧
    ∀ d, atLength A d ≤ Cost.multiplicity r len d * (3*(2*n)*r) := by
  intro z len
  have lim := (tests_spec A).1
  have uniform (S : Finset ℕ) : ∑ q ∈ S, tests A q ≤ S.card * (3*(2*n)*r) := by
    simpa using sum_le_sum (s := S) (fun q _ => lim q)
  refine ⟨tests_partition A,?_,fun _ => uniform _⟩
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add (lim _) (uniform _)

/-- Allow one search at each short distance. Only the excess remains
unaccounted for in the pair budget. This excess is zero when every
short distance is used by at most one search. -/
def repeats (A : PairMatrix F r n) (d : ℕ) : ℕ :=
  atLength A d - 3*(2*n)*r

theorem billed_pairs (A : PairMatrix F r n) :
    let z := run A
    let len := lengths ∅ z.path
    (z.probes : ℝ) ≤ 3 * (↑(2*n) : ℝ) * r * Cost.searchBudget r len +
      ↑(∑ d ∈ Cost.short r, repeats A d) ∧
    ∀ d, repeats A d ≤ (Cost.multiplicity r len d - 1) * (3*(2*n)*r) := by
  intro z len
  obtain ⟨sum,late,early⟩ := metered_split A
  constructor
  · have le : z.probes - ∑ d ∈ Cost.short r, repeats A d ≤
        3*(2*n)*r*(1+(Cost.short r).card+(Cost.tail r len).card) := by
      have h : (∑ d ∈ Cost.short r, atLength A d) ≤
          ∑ d ∈ Cost.short r, (3*(2*n)*r + repeats A d) := by
        apply sum_le_sum
        intro d _
        unfold repeats
        omega
      rw [sum_add_distrib,sum_const,smul_eq_mul] at h
      rw [show 3*(2*n)*r*(1+(Cost.short r).card+(Cost.tail r len).card) =
          (1+(Cost.tail r len).card) * (3*(2*n)*r) + (Cost.short r).card * (3*(2*n)*r)
          by ring]
      exact Nat.sub_le_iff_le_add.mpr (sum.trans_le ((Nat.add_le_add late h).trans_eq
        (Nat.add_assoc _ _ _).symm))
    unfold Cost.searchBudget
    exact_mod_cast (Nat.sub_le_iff_le_add.mp le)
  · intro d
    rw [Nat.sub_mul,one_mul]
    exact Nat.sub_le_sub_right (early d) _

theorem actual_search_bound (A : PairMatrix F r n) :
    let z := run A
    (z.probes : ℝ) ≤ 3 * (↑(2*n) : ℝ) * r * (1 + 2 * (r.sqrt : ℝ)) +
      ↑(∑ d ∈ Cost.short r, repeats A d) := by
  have bound := Cost.searchBudget_sqrt ((verified A).1.deficit (comparison A))
  exact (billed_pairs A).1.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left bound (by positivity)) _)

end UMP.HI.Carry
