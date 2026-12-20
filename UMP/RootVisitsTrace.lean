import UMP.RootVisitsMeter

/-! # Ordered pivots and failed registries on the very sweep being priced

Each failed comparison passes its actual registry to the next query.
A success identifies the actual call to ask. At every depth it carries
the ordered pivot relative to the classes *after* the comparison and
preserves every previously certified cursor gap.
-/

namespace UMP.Root.UnitStep.Stack
open UMP.Profile Cursor

variable {F K X R S T M J : Type} [Field F] [Field K]
  [DecidableEq R] [DecidableEq X] {σ : F →+* K} {d : Device R S T M}
  {dir : M → R → X → K} {ok : M → S → Prop}
  {chain : M → R → R → T → Prop} {record : M → R → R → T → S → Prop}

/-- A proof trace, with no logging required at run time. -/
inductive Audit (d : Device R S T M) (record : M → R → R → T → S → Prop) :
    List (R × R) → M → Registry R S → Run R S T M → Prop where
  | done (m s) : Audit d record [] m s ⟨m,s,[],0⟩
  | miss {i j qs m s z} (b : Answer (Registry R S) T)
      (opened : openPair (d.snap m) i j s = b)
      (failed : b.out = none)
      (rest : Audit d record qs m b.state z) :
      Audit d record ((i,j)::qs) m s {z with visits := b.visits + z.visits}
  | hit {i j t qs m s z} (b : Answer (Registry R S) T)
      (opened : openPair (d.snap m) i j s = b)
      (passed : b.out = some t)
      (asked : ((d.snap m).ask i j s.2).out = some t)
      (saved : record m i j t b.state.2)
      (rest : Audit d record qs (d.commit m i j t) b.state z) :
      Audit d record ((i,j)::qs) m s
        {z with pivots := ((i,j),t)::z.pivots, visits := b.visits + z.visits}

omit [DecidableEq X] in
private theorem opened_ask {q : Engine R S T} {i j : R} {s : Registry R S} {t : T}
    (passed : (openPair q i j s).out = some t) :
    (q.ask i j s.2).out = some t := by
  unfold openPair at passed
  split at passed
  · dsimp only at passed
    cases h : (q.ask i j s.2).out <;> rw [h] at passed <;> exact passed
  · contradiction

variable [Fintype R]

theorem Model.audit (h : Model σ d dir ok chain record)
    {event : M → R → R → T → S → Prop}
    (save : ∀ m i j t s, ok m s → chain m i j t → record m i j t s → event m i j t s)
    (qs : List (R × R)) (m : M) (s : Registry R S) (hs : Valid (dir m) (ok m) s) :
    Audit d event qs m s (Stack.sweep d qs m (d.snap m) s) := by
  induction qs generalizing m s with
  | nil => exact .done _ _
  | cons pair qs ih =>
    obtain ⟨i,j⟩ := pair
    obtain ⟨good,_,win,_⟩ := (h.correct m).openPair i j hs
    rw [Stack.sweep]
    dsimp only
    cases eq : (openPair (d.snap m) i j s).out with
    | none => exact .miss _ rfl eq (ih _ _ good)
    | some t =>
      obtain ⟨yes,tr⟩ := win t eq
      obtain ⟨run,next⟩ := h.next m i j t _ good.2 yes
      exact .hit _ rfl eq (opened_ask eq) (save m i j t _ good.2 yes tr)
        (ih _ _ ⟨run.valid.sound good.1,next⟩)

variable [DecidableEq F]

def CursorSafe (d : Device R S T M) (xs : List R) (m : Panel J R F M)
    (i j : J) (p : Path R T) : Prop :=
  ∀ (v : J) (rest : List R), Gap xs rest (masked (d.snap m.2).active (m.1 v)) →
    let n := (d.rise xs).commit m i j p
    Gap xs rest (masked (d.snap n.2).active (n.1 v))

theorem Model.from_order (h : Model σ d dir ok chain record) (xs : List R)
    (m : Panel J R F M) (i j : J) (p : Path R T) (s : Registry R S)
    (good : Valid (dir m.2) (ok m.2) s)
    (yes : Chain m.1 (chain m.2) i j p)
    (ord : OrderedPivot (xs.filter (d.snap m.2).active) (m.1 i) (m.1 j) s.1 p.1.1 p.1.2) :
    CursorSafe d xs m i j p := by
  intro v rest gap
  obtain ⟨run,_⟩ := h.next m.2 p.1.1 p.1.2 p.2 _ good.2 yes.2
  let pivot : Pivot R F := ⟨p.1.1,p.1.2,m.1 i,m.1 j,yes.1⟩
  let n := d.commit m.2 p.1.1 p.1.2 p.2
  have keep (e : R) := ((h.correct n).screen e).mp
  have old := (h.correct m.2).screen
  have use := run.valid
  have gd : Good R xs (.pivot (m.1 i) (m.1 j) p.1.1 p.1.2 (d.snap n).active) := by
    refine ⟨_,_,ord,?_⟩
    intro e he
    have live := keep e he
    exact ⟨(old _).mpr (use.live _ live),
      fun eq => (independent_iff _ _).mp (use.left e live) (good.1 _ _ eq),
      fun eq => (independent_iff _ _).mp (use.right e live) (good.1 _ _ eq)⟩
  simp only [Device.rise,correct_eq]
  exact (Progress.mask_update (p := pivot) use old keep (m.1 v)) ▸ gap.pivot gd

end UMP.Root.UnitStep.Stack

namespace UMP.Root.UnitStep.Stack.Tower
variable (F : Type) [Field F] [DecidableEq F] {U : Type} (R : ℕ → Type)
    [∀ j, DecidableEq (R j)] [∀ j, Fintype (R j)]
    (x : ∀ j, R j → U) (y : ∀ j, R (j+1) → U) (order : ∀ j, List (R j))

/-- Every successful comparison has this certificate all the way down
to the sources. The class maps here are the returned registry. -/
def Observed : (k : ℕ) →
    let b := build F R x y order k
    b.M → R k → R k → b.T → b.S → Prop
  | 0 => fun _ _ _ _ _ => True
  | k+1 =>
    let b := build F R x y order k
    fun m i j t s =>
      CursorSafe b.d (order k) m i j t ∧
      Trace ((order k).filter (b.d.snap m.2).active) m.1 (Observed k m.2) i j t s

private theorem observed_model (k : ℕ)
    (covers : ∀ j, j < k → ∀ u, u ∈ order j) :
    let b := build F R x y order k
    ∃ (K : Type) (_ : Field K) (σ : F →+* K) (r : b.M → R k → R 0 → K)
      (ok : b.M → b.S → Prop) (tr : b.M → R k → R k → b.T → b.S → Prop),
      Model σ b.d r ok b.chain tr ∧ ∀ m i j t s, ok m s → b.chain m i j t →
        tr m i j t s → Observed F R x y order k m i j t s := by
  induction k with
  | zero =>
    exact ⟨F,_,_,_,_,_,origin_model F (R 0),fun _ _ _ _ _ _ _ _ => trivial⟩
  | succ k ih =>
    obtain ⟨K,field,σ,r,ok,tr,h,save⟩ := ih (fun j hj => covers j (by omega))
    refine ⟨_,_,_,_,_,_,h.rise (R (k+1)) (order k) (covers k (by omega)),?_⟩
    intro m i j t s good yes logged
    exact ⟨h.from_order (order k) m i j t s good yes logged.1,logged.1,
      save _ _ _ _ _ good.2 yes.2 logged.2⟩

theorem observed_phase (k : ℕ)
    (covers : ∀ j, j < k → ∀ u, u ∈ order j)
    (qs : List (R k × R k)) (m : (build F R x y order k).M) :
    let b := build F R x y order k
    Audit b.d (Observed F R x y order k) qs m (id,b.d.init) (phase b.d qs m) := by
  obtain ⟨K,field,σ,r,ok,tr,h,save⟩ := observed_model F R x y order k covers
  exact h.audit save qs m _ (Valid.fresh _ (h.fresh m))

end UMP.Root.UnitStep.Stack.Tower
