import UMP.HICumulative
import UMP.HIContactGrid

/-! # Same-distance proposals on a changing selection -/

namespace UMP.HI.Bulk
open Dictionary Config Cover Layers Finset Reverse
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s u v : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}


/-- Facts needed to reuse the initial chart. -/
structure Position (A : PairMatrix F r n) (s : UMP.Selection n) (j : ℕ)
    (u : UMP.Selection n) : Prop where
  ready : Ready A j u
  old : Retained A s u
  grow : s.card ≤ u.card

theorem opening (h : Ready A j s) : Position A s j s :=
  ⟨h,retained_start h.1,le_rfl⟩

omit [DecidableEq F] in
theorem shortest (h : Ready A j u) (g : Gain A u v) (len : distance u v = 2*j+1) :
    Shortest A u v :=
  ⟨g,fun _ f => len.le.trans (h.2 _ f)⟩

theorem Position.move (h : Position A s j u) (g : Gain A u v)
    (len : distance u v = 2*j+1) : Position A s j v :=
  ⟨UMP.Reserve.next_ready h.ready g len,h.old.next (shortest h.ready g len),
    h.grow.trans (by rw [g.2]; omega)⟩

/-- Full rank is decided on t even after other exchanges. -/
def attempt (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (j : ℕ) (u v : UMP.Selection n) : Bool × ℕ :=
  if v.card = u.card + 1 ∧ distance u v = 2*j+1 ∧ 2*v.card ≤ r then
    localTest s t v
  else (false,0)

theorem attempt_spec (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (pos : Position A s j u) (v : UMP.Selection n) :
    let z := attempt s t j u v
    (z.1 = true ↔ Gain A u v ∧ distance u v = 2*j+1) ∧ z.2 ≤ gaussianLimit r n := by
  simp only [attempt]
  split
  · next h =>
    obtain ⟨card,len,fit⟩ := h
    obtain ⟨exactTest,cost⟩ := cumulative_test hs bound hit (pos.grow.trans
      (show u.card ≤ v.card by omega)) fit
    refine ⟨exactTest.trans ⟨?_,?_⟩,cost⟩
    · rintro ⟨_,_,base⟩
      exact ⟨⟨base.independent,card⟩,len⟩
    · rintro ⟨g,e⟩
      exact (pos.move g e).old
  · next h =>
    refine ⟨⟨fun e => (by cases e),?_⟩,Nat.zero_le _⟩
    rintro ⟨g,e⟩
    exact (h ⟨g.2,e,g.1.bound⟩).elim

/-- Equality with a fresh rank test covers negative answers too. -/
theorem attempt_eq (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (pos : Position A s j u) (v : UMP.Selection n) :
    (attempt s t j u v).1 = UMP.Reserve.check A u j v := by
  apply Bool.eq_iff_iff.mpr
  rw [(attempt_spec hs bound hit pos v).1]
  simp only [UMP.Reserve.check,Bool.and_eq_true,decide_eq_true_eq,rankTest_iff,Gain]
  tauto

end UMP.HI.Bulk
