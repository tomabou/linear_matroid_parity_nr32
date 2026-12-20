import UMP.HIWave

/-! # Traverse the remaining live edges once after a primary contact -/

namespace UMP.HI.Bulk
open Dictionary Config Cover Layers Finset Reverse
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s u v : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}


abbrev Cell (n r N : ℕ) := Vertex n r (N+1) × Vertex n r (N+1)

def visible (t : State (Vertex n r (N+1)) F) (e : Cell n r N) :=
  t.labeled e.1 && t.labeled e.2 && t.A e.1 e.2 != 0 &&
    (t.path e.1).head? != (t.path e.2).head?

/-- The label set is toggled against u. The table is always relative to s. -/
def scan (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F) (j : ℕ) :
    List (Cell n r N) → UMP.Selection n → Wave n
  | [],u => restAt u
  | e :: es,u =>
    if skip r j u then restAt u else
    if visible t e then
      let v := project u t e.1 e.2
      let a := attempt s t j u v
      if a.1 then (scan s t j es v).record [v] a.2
      else (scan s t j es u).record [] a.2
    else (scan s t j es u).record [] 0

theorem scan_spec (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (pos : Position A s j u) (es : List (Cell n r N)) :
    Valid A j u es.length (scan s t j es u) := by
  induction es generalizing u with
  | nil => exact idle pos.ready
  | cons e es ih =>
    rw [scan,List.length_cons]
    split
    · exact idle pos.ready
    split
    · obtain ⟨test,cost⟩ := attempt_spec hs bound hit pos (project u t e.1 e.2)
      dsimp only
      split
      · next h =>
        obtain ⟨g,len⟩ := test.mp h
        exact (ih (pos.move g len)).take pos.ready g len cost
      · exact (ih pos).miss cost
    · exact (ih pos).miss (Nat.zero_le _)

/-- A completely unsuccessful sweep rules out every visible proposal.
This does not claim that newly exposed paths occur on the old lists. -/
theorem scan_empty (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) (pos : Position A s j u)
    {es : List (Cell n r N)} (empty : (scan s t j es u).path = []) :
    ∀ e ∈ es, visible t e = true →
      ¬ (Gain A u (project u t e.1 e.2) ∧ distance u (project u t e.1 e.2) = 2*j+1) := by
  induction es with
  | nil => simp
  | cons a es ih =>
    rw [scan] at empty
    intro e m seen yes
    split at empty
    · next sk => exact (optimal_iff_no_gain pos.ready.1).mp (pos.ready.optimal sk) ⟨_,yes.1⟩
    rcases List.mem_cons.mp m with h|m
    · subst e
      simp only [seen,ite_true,(attempt_spec hs bound hit pos _).1.mpr yes,
        Wave.record,List.singleton_append] at empty
      contradiction
    · apply ih _ e m seen yes
      split at empty
      · dsimp only at empty
        split at empty
        · simp [Wave.record] at empty
        · exact empty
      · exact empty

def front (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (j : ℕ) (x y : Vertex n r (N+1)) :=
  let v := project s t x y
  let a := validate s t v
  if a.1 then (scan s t j (grid s t) v).record [v] a.2
  else (scan s t j (grid s t) s).record [] a.2

theorem front_spec (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    Valid A j s (2*n*r+1) (front s t j x y) := by
  have pos := opening (hit_ready hs bound hit).2
  have cost := validate_work hs bound hit
  have sized (w) (h : Position A s j w) :
      Valid A j w (2*n*r) (scan s t j (grid s t) w) := by
    have a := scan_spec hs bound hit h (grid s t)
    exact ⟨a.steps,a.size.trans (grid_bound hs bound hit),a.bound⟩
  simp only [front]
  split
  · next ok =>
    have g : Gain A s (project s t x y) :=
      ⟨rankTest_iff.mp ((validate_eq hs bound hit).symm.trans ok),(hit_shape hs bound hit).1⟩
    have len : distance s (project s t x y) = 2*j+1 := (hit_shape hs bound hit).2
    exact (sized _ (pos.move g len)).take pos.ready g len cost
  · exact (sized _ pos).miss cost

theorem front_empty (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (empty : (front s t j x y).path = []) :
    ¬ Independent A (project s t x y) ∧ 0 < t.used ∧
    ∀ e ∈ grid s t, visible t e = true →
      ¬ (Gain A s (project s t e.1 e.2) ∧ distance s (project s t e.1 e.2) = 2*j+1) := by
  simp only [front] at empty
  split at empty
  · simp [Wave.record] at empty
  · next fail =>
    have no : ¬ Independent A (project s t x y) :=
      fun h => fail ((validate_eq hs bound hit).trans (rankTest_iff.mpr h))
    exact ⟨no,Nat.pos_of_ne_zero (fun h => no (plain_shortest hs bound hit h).1.1),
      scan_empty hs bound hit (opening (hit_ready hs bound hit).2) empty⟩

end UMP.HI.Bulk
