import UMP.HIMergeComplete
import UMP.HIMergeDrive
import UMP.HIMergeRankTail

/-!
# All ranks, without validation, recovery, or an initial sweep on each hit

Pair tests are only one component of the eventual instruction count.
The repeated-search solver is also used as a separate long suffix, where
the number of calls is at most floor(sqrt r) plus the final negative call.
-/

namespace UMP.HI.Carry
open Dictionary Augment Reverse Layers Cover Finset
variable {F : Type} [Field F] [DecidableEq F] {n r f j k N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {T : Stored.Packed F s Z} {A : PairMatrix F r n}
    {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem schedule_hit (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (schedule T N k).1 = .hit t j x y) :
    let u := project s t x y
    let W := Z \ spent (t.path x ++ t.path y)
    Shortest A s u ∧ ∃ g : Completed A u W,
      Stored.unpack (Stored.exchange u W T) = fundamental g := by
  intro u W
  rw [schedule_normal h good] at hit
  have hs := (Coord.independent h s).mpr h.independent
  have p := hit_completed hs bound hit
  rw [Coord.active h] at p
  have sub : W ⊆ Z := sdiff_subset
  have g := (Coord.completed h u sub).mp p
  exact ⟨(Coord.shortest h s u).mp (project_shortest hs bound hit),g,updated h good g sub⟩

theorem drive_spec (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (fuel : r/2 < s.card + f) :
    let z := drive f s Z T
    Route A s z.path z.last ∧ z.toSnapshot.valid A ∧ z.active ⊆ Z ∧
    z.calls = z.path.length + 1 ∧ z.probes ≤ z.calls * (3*(2*n)*r) := by
  induction f generalizing s Z with
  | zero => have := h.independent.bound; omega
  | succ f ih =>
    obtain ⟨bill,post⟩ := schedule_frozen h good (Nat.le_add_right (2*n) r) (r/2)
    rw [drive]
    dsimp only
    cases hit : (schedule T (2*n+r) (r/2)).1 with
    | done t =>
      rw [hit] at post
      have rd : Ready A (r/2) s := post.2.2.2.2
      have opt := rd.optimal (by simp only [skip,decide_eq_true_eq]; omega)
      exact ⟨.halt h.independent ((optimal_iff_no_gain h.independent).mp opt),
        ⟨h,good⟩,Subset.refl _,rfl,by simpa only [one_mul] using bill⟩
    | hit t j x y =>
      obtain ⟨sh,g,update⟩ := schedule_hit h good (Nat.le_add_right (2*n) r) hit
      obtain ⟨run,val,sub,calls,probes⟩ := ih g update (by have := sh.1.2; omega)
      refine ⟨.advance h.independent sh run,val,sub.trans sdiff_subset,
        congrArg Nat.succ calls,?_⟩
      dsimp only
      rw [Nat.succ_mul _ (3*(2*n)*r),Nat.add_comm (schedule T (2*n+r) (r/2)).2]
      exact Nat.add_le_add probes bill

theorem verified (A : PairMatrix F r n) :
    let z := run A
    Route A ∅ z.path z.last ∧ z.toSnapshot.valid A ∧ Optimal A (solve A) ∧
    z.calls ≤ r/2+1 ∧ z.probes ≤ z.calls * (3*(2*n)*r) := by
  obtain ⟨⟨h,good⟩,_,join⟩ := prepare_spec A
  obtain ⟨tail,val,_,calls,probes⟩ := drive_spec (f := r/2+1) h good (by omega)
  have cap := tail.capacity
  exact ⟨join tail,val,tail.optimal,calls.trans_le (by omega),probes⟩

theorem optimal (A : PairMatrix F r n) : Optimal A (solve A) := (verified A).2.2.1

theorem long_suffix (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (ready : Ready A (longLayer r) s) {pre : List (UMP.Selection n)}
    (join : ((∅ : UMP.Selection n) :: pre).getLast? = some s) {initial : ℕ}
    (bill : initial ≤ (longLayer r-2) * (3*(2*n)*r)) :
    let z := drive (r/2+1) s Z T
    Route A s z.path z.last ∧ z.calls ≤ r.sqrt+1 ∧
      ((initial + z.probes : ℕ) : ℝ) ≤ 3 * (↑(2*n) : ℝ) * r *
        Cost.searchBudget r (lengths ∅ (pre ++ z.path)) := by
  obtain ⟨tail,_,_,calls,probes⟩ := drive_spec (f := r/2+1) h good (by omega)
  refine ⟨tail,?_,?_⟩
  · rw [calls]
    exact Nat.succ_le_succ (tail.long_count ready (longLayer_large r)).2
  · simpa only [Nat.cast_ofNat] using tail.combined_search ready join bill calls.le probes

end UMP.HI.Carry
