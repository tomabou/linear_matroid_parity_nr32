import UMP.HIWaveSolver

/-! # What must happen before the solver pays for a representative test? -/

namespace UMP.HI.Bulk
open Dictionary Config Cover Layers Reverse Adaptive
open Layered (cutoff)
variable {F : Type} [Field F] [DecidableEq F] {n r N j k a b f : ℕ} {s u v : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}


/-- A further exchange of exactly the same length survived a
productive traversal of a real hit table. -/
def surviving (A : PairMatrix F r n) (s : UMP.Selection n) (k : ℕ) :=
  Ready A 2 s ∧ ∃ t j x y, (execute A s (2*n+r) k).1 = .hit t j x y ∧
    (collect s t j x y).path ≠ [] ∧ ∃ v,
      Gain A (collect s t j x y).last v ∧ distance (collect s t j x y).last v = 2*j+1

omit [DecidableEq F] in
theorem Chain.lower {l : List (UMP.Selection n)} (h : Chain A j s l u)
    (pos : l ≠ []) (hs : Ready A a s) : a ≤ j := by
  cases h with
  | nil => contradiction
  | step _ g len _ => have := hs.2 _ g; omega

omit [DecidableEq F] in
theorem advance_ready (hs : Ready A j s) (closed : ¬∃ v, Gain A s v ∧ distance s v = 2*j+1) :
    Ready A (j+1) s := by
  refine ⟨hs.1,?_⟩
  intro v g
  have := hs.2 v g
  have ne : distance s v ≠ 2*j+1 := fun e => closed ⟨v,g,e⟩
  have := g.length
  omega

/-- Once there is more fuel than the number of remaining short
lengths, strict advancement would force an early exit. -/
theorem early_surviving (hs : Ready A a s) (base : 2 ≤ a)
    (upper : a ≤ 2+f) (room : 2+f < a+b) (spent : (early A f b s).fallback = some .exhausted) :
    ∃ u ∈ s :: (early A f b s).path, surviving A u (2+f) := by
  induction b generalizing s a with
  | zero =>
    -- A successful final wave may have consumed exactly the last layer.
    -- The induction maintains a ≤ 2+f, so this branch is unreachable.
    omega
  | succ b ih =>
    rw [early] at spent ⊢
    split
    · next yes => rw [ite_eq_left yes] at spent; contradiction
    · next no =>
      rw [ite_eq_right no] at spent
      dsimp only at spent ⊢
      cases hit : (execute A s (2*n+r) (2+f)).1 with
      | done => rw [hit] at spent; contradiction
      | hit t j x y =>
        rw [hit] at spent
        dsimp only at spent ⊢
        split at spent
        · change some Exit.stuck = some Exit.exhausted at spent; contradiction
        · next ne =>
          rw [ite_eq_right ne]
          let w := collect s t j x y
          have non : w.path ≠ [] := fun h => ne (List.isEmpty_iff.mpr h)
          have chain := (collect_spec hs.1 (Nat.le_add_right _ _) hit).steps
          have lo := chain.lower non hs
          have hi := (hit_ready hs.1 (Nat.le_add_right _ _) hit).1
          by_cases still : ∃ v, Gain A w.last v ∧ distance w.last v = 2*j+1
          · refine ⟨s,List.mem_cons_self,⟨hs.1,?_⟩,t,j,x,y,hit,non,still⟩
            intro v g
            have := hs.2 v g
            omega
          · have rd : Ready A (j+1) w.last := advance_ready chain.segment.ready still
            obtain ⟨u,mem,left⟩ := ih rd (by omega) (by omega) (by omega) spent
            exact ⟨u,chain.visited mem,left⟩

theorem no_small_tests (A : PairMatrix F r n) (hr : r < 4) : (run A).tests = 0 := by
  have small : r.sqrt ≤ 1 := by
    have h := Nat.sqrt_le r
    by_contra! b
    have : 2*2 ≤ r.sqrt*r.sqrt := Nat.mul_le_mul b b
    omega
  have sk (s : UMP.Selection n) : skip r (cutoff r) s = true := by
    unfold skip
    apply decide_eq_true
    unfold cutoff
    omega
  have cut : cutoff r - 2 = 0 := by unfold cutoff; omega
  have q : quota r = 0 := by unfold quota runLimit; omega
  simp [run,q,cut,early,shortRun,late,sk,Report.concat,liftTrace,halt,Trace.thenRun,stop]

/-- Positive tests require failure of a *specific* property of the
actual search. No assumption on ranks, distances or the initial gap. -/
theorem obstruction (A : PairMatrix F r n) (paid : 0 < (run A).tests) :
    ∃ u ∈ (Stored.fast A).2 :: (run A).path,
      dry A u (cutoff r) ∨ dry A u (r/2) ∨ surviving A u (cutoff r) := by
  rcases fallback_reason A paid with ⟨_,spent⟩|⟨u,m,h⟩
  · have big : 2 ≤ r.sqrt := by
      by_contra! lt
      have bound := Nat.lt_succ_sqrt r
      have le := Nat.mul_le_mul (show r.sqrt.succ ≤ 2 by omega) (show r.sqrt.succ ≤ 2 by omega)
      exact (Nat.ne_of_gt paid) (no_small_tests A (bound.trans_le le))
    have eq : 2+(cutoff r-2) = cutoff r := by unfold cutoff; omega
    have more : 2+(cutoff r-2) < 2+quota r := by unfold quota runLimit cutoff; omega
    obtain ⟨u,m,h⟩ := early_surviving (Adaptive.initial A).1 le_rfl (Nat.le_add_right _ _) more spent
    rw [eq] at h
    refine ⟨u,?_,.inr (.inr h)⟩
    rcases List.mem_cons.mp m with e|mem
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ mem))
  · exact ⟨u,m,h.imp_right Or.inl⟩

end UMP.HI.Bulk
