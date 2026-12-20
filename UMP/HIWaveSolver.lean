import UMP.HIWaveLong

/-! # A complete solver allowing multiple gains per hit at all distances -/

namespace UMP.HI.Bulk
open Dictionary Config Cover Layers Reverse Adaptive
open Layered (cutoff)
variable {F : Type} [Field F] [DecidableEq F] {n r N j k a b f : ℕ} {s u v : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}


def quota (r : ℕ) := 2*r.sqrt - runLimit r
def first (A : PairMatrix F r n) := early A (cutoff r-2) (quota r) (Stored.fast A).2
def second (A : PairMatrix F r n) := late A (cutoff r) (r/2+1) (first A).answer

def run (A : PairMatrix F r n) : Report n :=
  let start := Stored.fast A
  let p := early A (cutoff r-2) (quota r) start.2
  let q := late A (cutoff r) (r/2+1) p.answer
  let z := p.concat q
  {z with path := start.1 ++ z.path}

def solve (A : PairMatrix F r n) := (run A).answer

theorem stages (A : PairMatrix F r n) :
    Early A (Stored.fast A).2 (cutoff r-2) (quota r) (first A) ∧
    Ready A (cutoff r) (first A).answer ∧
    Late A (first A).answer (cutoff r) (second A) := by
  have h : Early A (Stored.fast A).2 (cutoff r-2) (quota r) (first A) :=
    early_spec (Adaptive.initial A).1 _ _
  have rd : Ready A (cutoff r) (first A).answer := by
    have ready := h.segment.ready
    rw [show 2+(cutoff r-2) = cutoff r by unfold cutoff; omega] at ready
    exact ready
  exact ⟨h,rd,late_spec _ (by unfold cutoff; omega) rd (by omega)⟩

theorem verified (A : PairMatrix F r n) :
    let z := run A
    Route A ∅ z.path z.answer ∧ Optimal A z.answer ∧ z.path.length = z.answer.card ∧
    Budget r z ∧ z.runs ≤ runLimit r + quota r ∧
    (z.fallback = none ∧ z.recovery = none → z.tests = 0) ∧
    (∀ [_inst : Fintype F], z.tests ≤ window (Fintype.card F) r (cutoff r-2) 2 +
       recoveryCost (Fintype.card F) r z.recovery) := by
  obtain ⟨hp,rd,hq⟩ := stages A
  have route : Route A ∅ (run A).path (run A).answer :=
    (Adaptive.initial A).2 (hp.segment.join hq.route)
  have paid := hp.paid.join hq.paid
  refine ⟨route,route.optimal,by simpa using route.length.symm,
    ⟨paid.pairs,paid.contacts,paid.cells,paid.work⟩,?_,?_,?_⟩
  · change (first A).runs + (second A).runs ≤ runLimit r + quota r
    have := UMP.Reserve.tail_bound rd hq.route
    have := hp.calls
    have := hq.calls
    unfold runLimit
    omega
  · rintro ⟨x,y⟩
    exact Nat.add_eq_zero_iff.mpr ⟨hp.clean x,hq.clean y⟩
  · intro inst
    apply Nat.add_le_add hp.bound
    change (second A).tests ≤ recoveryCost (Fintype.card F) r (second A).recovery
    have h := hq.bound (_inst := inst)
    cases e : (second A).recovery with
    | none => exact (hq.clean e).le
    | some b => rw [e] at h; exact h.2

theorem optimal (A : PairMatrix F r n) : Optimal A (solve A) := (verified A).2.1

theorem probe_bounds (A : PairMatrix F r n) (hr : 0 < r) :
    let z := run A
    z.runs ≤ 2*r.sqrt ∧ z.pairs ≤ 6*(2*n)*r*r.sqrt ∧
    z.cells ≤ 2*r.sqrt*(3*(2*n)*r+n+1) ∧ z.gaussian ≤ z.cells * gaussianLimit r n := by
  obtain ⟨_,_,_,paid,lim,_⟩ := verified A
  have pos : 1 ≤ r.sqrt := by
    have := Nat.lt_succ_sqrt r
    by_contra! h
    rw [show r.sqrt = 0 by omega] at this
    omega
  have bound : (run A).runs ≤ 2*r.sqrt := lim.trans (by unfold quota runLimit cutoff; omega)
  exact ⟨bound,paid.pairs.trans ((Nat.mul_le_mul_right _ bound).trans_eq (by ring)),
    paid.cells.trans (Nat.mul_le_mul_right _ (paid.contacts.trans bound)),paid.work⟩

theorem early_clean (hs : Ready A 2 s) (h : (early A f b s).fallback = none) :
    (early A f b s).answer ∈ s :: (early A f b s).path := by
  induction b generalizing s with
  | zero => rw [early] at h; contradiction
  | succ b ih =>
    rw [early] at h ⊢
    split
    · exact List.mem_cons_self
    · next no =>
      rw [ite_eq_right no] at h
      dsimp only at h ⊢
      cases hit : (execute A s (2*n+r) (2+f)).1 with
      | done => exact List.mem_cons_self
      | hit t j x y =>
        rw [hit] at h
        dsimp only at h ⊢
        split at h
        · contradiction
        · next ne =>
          rw [ite_eq_right ne]
          have hw := collect_spec hs.1 (Nat.le_add_right _ _) hit
          exact hw.steps.visited (ih (hw.steps.ready hs) h)

/-- A positive count of representative tests implies many productive
short waves or a real obstruction to this particular grid procedure. -/
theorem fallback_reason (A : PairMatrix F r n) (paid : 0 < (run A).tests) :
    (quota r ≤ (first A).path.length ∧ (run A).fallback = some .exhausted) ∨
      ∃ u ∈ (Stored.fast A).2 :: (run A).path, dry A u (cutoff r) ∨ dry A u (r/2) := by
  obtain ⟨hp,rd,hq⟩ := stages A
  cases e : (first A).fallback with
  | none =>
    have bad : (second A).recovery ≠ none := fun h =>
      (Nat.ne_of_gt paid) ((verified A).2.2.2.2.2.1 ⟨e,h⟩)
    obtain ⟨u,mem,stuck⟩ := hq.blocked bad
    right
    refine ⟨u,?_,.inr stuck⟩
    change u ∈ (Stored.fast A).2 :: ((Stored.fast A).1 ++ ((first A).path ++ (second A).path))
    have visited := early_clean (Adaptive.initial A).1 (f := cutoff r-2) (b := quota r) e
    rcases List.mem_cons.mp mem with eq|m
    · subst u
      rcases List.mem_cons.mp visited with eq|m
      · exact List.mem_cons.mpr (.inl eq)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ m))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ m))
  | some tag =>
    cases tag with
    | exhausted => exact .inl ⟨hp.used e,e⟩
    | stuck =>
      obtain ⟨u,mem,d⟩ := hp.blocked e
      rw [show 2+(cutoff r-2) = cutoff r by unfold cutoff; omega] at d
      right
      refine ⟨u,?_,.inl d⟩
      rcases List.mem_cons.mp mem with eq|m
      · exact List.mem_cons.mpr (.inl eq)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ m))

end UMP.HI.Bulk
