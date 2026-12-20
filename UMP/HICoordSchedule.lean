import UMP.HICoordNormalize
import UMP.HIFreezeProofJoined

/-!
# Restart the HI scheduler at any stored completed basis

The numerical entry point reads a packed table, without a call to the
initial basis sweep. Both branches inherit the exchange certificate
over the original matrix and the actual surviving singleton labels.
-/

namespace UMP.HI.Reverse
open Dictionary Augment Cover Config

variable {F : Type} [Field F] [DecidableEq F] {n r k N : ℕ}
    {A : PairMatrix F r n} {s u : UMP.Selection n} {Z W : Finset (Fin r)}
    {T : Stored.Packed F s Z}

theorem schedule_normal (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (N k : ℕ) : schedule T N k = execute (Coord.normal h) s N k := by
  rw [schedule,good,execute_eq,chartAt]
  let f (W : Finset (Fin r)) (M : Three.Data s W F) :=
    Config.measured (sorted (s := s) (Z := W) (N := N)) (fill M (N+1)) k
  have same (W : Finset (Fin r)) (M : Three.Data s W F) (e : W = Z)
      (eq : cast (congrArg (fun U => Three.Data s U F) e) M = fundamental h) :
      f Z (fundamental h) = f W M := by
    subst W
    change M = _ at eq
    rw [eq]
  exact same _ _ (Coord.active h) (Coord.table h)

/-- The actual filled table, with all the original endpoint labels. -/
theorem chart_normal (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (N : ℕ) : chartAt (Coord.normal h) s N = fill (Stored.unpack T) (N+1) := by
  rw [chartAt,good]
  have same (W : Finset (Fin r)) (M : Three.Data s W F) (e : W = Z)
      (eq : cast (congrArg (fun U => Three.Data s U F) e) M = fundamental h) :
      fill M (N+1) = fill (fundamental h) (N+1) := by
    subst W
    change M = _ at eq
    rw [eq]
  exact same _ _ (Coord.active h) (Coord.table h)

/-- The stopped state and all exchange tests refer to the given basis.
No fresh completion of the input appears in this specification. -/
def AtBasis (h : Completed A s Z) (N k : ℕ) (t : State (Vertex n r (N+1)) F) : Prop :=
  let c := setup s Z N
  let D := c.frozen t k
  D.Clock (c.view t).time ∧ D.Inspected (c.view t).time t.A ∧ D.Feasible t.A ∧
  Result h (embed n r (N+1)) c t k ∧ Layers.Ready A k s

omit [DecidableEq F] in
theorem normal_result (h : Completed A s Z) (g : Completed (Coord.normal h) s Z)
    {t : State (Vertex n r (N+1)) F}
    (p : Result g (embed n r (N+1)) (setup s Z N) t k) :
    Result h (embed n r (N+1)) (setup s Z N) t k := by
  obtain ⟨ps,used,stored,full,retained,rev,real,he,test⟩ := p
  refine ⟨ps,used,stored,full,retained,rev,⟨real.unit,?_⟩,he,?_⟩
  · intro i j hj
    rw [← Coord.same_table h (Finset.Subset.refl _) h g]
    exact real.entry i j hj
  · intro u W hw a
    simpa only [Exact,Coord.completed h u hw] using test u W hw a

theorem normal_pause (h : Completed A s Z) {t : State (Vertex n r (N+1)) F}
    (p : Pause (Coord.normal h) s N k t) : AtBasis h N k t := by
  unfold Pause at p
  rw [Coord.active h] at p
  obtain ⟨clock,ins,feas,⟨g,cert⟩,ready⟩ := p
  exact ⟨clock,ins,feas,normal_result h g cert,(Coord.ready h _ _).mp ready⟩

/-- Same test counter as in the canonical execution. This is a pair-test
bound, not a bound on the total number of RAM instructions. -/
theorem schedule_frozen (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (k : ℕ) :
    let z := schedule T N k
    z.2 ≤ 3*(2*n)*r ∧ Ensures (AtBasis h N k) (fun t j _ _ => AtBasis h N j t) z.1 := by
  rw [schedule_normal h good]
  obtain ⟨bill,p⟩ := execute_frozen ((Coord.independent h s).mpr h.independent) bound k
  refine ⟨bill,?_⟩
  cases e : (execute (Coord.normal h) s N k).1 with
  | done t => rw [e] at p; exact normal_pause h p
  | hit t j x y => rw [e] at p; exact normal_pause h p

/-- Executable update followed immediately by the next schedule.
The only numeric argument is the old packed table. -/
def resumeAt (T : Stored.Packed F s Z) (u : UMP.Selection n) (W : Finset (Fin r))
    (N k : ℕ) := schedule (Stored.exchange u W T) N k

theorem updated (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (g : Completed A u W) (hw : W ⊆ Z) :
    Stored.unpack (Stored.exchange u W T) = fundamental g := by
  rw [Stored.exchange_eq,good,Panels.Exec.restoreOrdered_spec h g hw]

theorem resumeAt_eq (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (g : Completed A u W) (hw : W ⊆ Z) (N k : ℕ) :
    resumeAt T u W N k = execute (Coord.normal g) u N k :=
  schedule_normal g (updated h good g hw) _ _

theorem resumeAt_frozen (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (g : Completed A u W) (hw : W ⊆ Z) (bound : 2*n ≤ N) (k : ℕ) :
    let z := resumeAt T u W N k
    z.2 ≤ 3*(2*n)*r ∧ Ensures (AtBasis g N k) (fun t j _ _ => AtBasis g N j t) z.1 :=
  schedule_frozen g (updated h good g hw) bound k

end UMP.HI.Reverse
