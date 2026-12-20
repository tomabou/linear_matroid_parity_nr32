import UMP.RootVisitsTrace

/-! # Persistent activity probes at an arbitrary level of the observed sweep

Observe one column on demand. The observer makes no lookups in a
registry. After a miss its old numerical snapshot is still correct.
After a hit, the certified gaps transfer across the actual commit.
-/

namespace UMP.Root.UnitStep.Stack
open Cursor

variable {F R S T M V : Type} [Field F] [DecidableEq F] [DecidableEq R]

/-- One request at each selected opening. The predicate may depend on
the current registry and table, including the result of earlier misses. -/
def requests (d : Device R S T M) (want : M → Registry R S → R → R → Bool) :
    List (R × R) → M → Registry R S → List (M × Bool)
  | [], _, _ => []
  | (i,j)::qs, m, s =>
    let b := openPair (d.snap m) i j s
    (m,want m s i j) :: requests d want qs
      (match b.out with | none => m | some t => d.commit m i j t) b.state

/-- A failed active test also contributes probes. Keep the stopping
entry in the suffix. This is the entire cursor state for one column. -/
def observe (col : M → V → F) : List V → List (M × Bool) → List Bool × ℕ
  | _, [] => ([],0)
  | rest, (_,false)::us => observe col rest us
  | rest, (m,true)::us =>
    let q := seek (nz (col m)) rest
    let t := observe col q.rest us
    (q.rest.head?.isSome :: t.1,q.visits+t.2)

theorem observe_price (col : M → V → F) (rest : List V) (us : List (M × Bool)) :
    (observe col rest us).2 ≤ rest.length + (us.filter Prod.snd).length := by
  induction us generalizing rest with
  | nil => simp [observe]
  | cons mb us ih =>
    rcases mb with ⟨m,_|_⟩
    · simpa [observe] using ih rest
    · have spent := (seek_bound (nz (col m)) rest).1
      have pay := ih (seek (nz (col m)) rest).rest
      simp only [observe,List.filter_cons,↓reduceIte,List.length_cons]
      omega

variable {d : Device R S T M} {record : M → R → R → T → S → Prop}
    {qs : List (R × R)} {m : M} {s : Registry R S} {z : Run R S T M}

theorem Audit.observe_eq (h : Audit d record qs m s z)
    (want : M → Registry R S → R → R → Bool)
    (xs : List V) (col : M → V → F) (live : M → Bool)
    (exactLive : ∀ m, (xs.find? (nz (col m))).isSome = live m)
    (safe : ∀ m i j t s, record m i j t s → ∀ rest, Gap xs rest (col m) →
      Gap xs rest (col (d.commit m i j t)))
    (rest : List V) (gap : Gap xs rest (col m)) :
    let us := requests d want qs m s
    (observe col rest us).1 = (us.filter Prod.snd).map (live ∘ Prod.fst) := by
  induction h generalizing rest with
  | done => rfl
  | @miss i j qs m s z b opened failed _ ih =>
    simp only [requests,opened,failed]
    cases yes : want m s i j
    · simpa [observe] using ih rest gap
    · simp only [observe,gap.hit,exactLive,List.filter_cons,↓reduceIte,
        List.map_cons,Function.comp_apply,ih _ gap.advance]
  | @hit i j t qs m s z b opened passed _ saved _ ih =>
    simp only [requests,opened,passed]
    have after := safe _ _ _ _ _ saved
    cases yes : want m s i j
    · simpa [observe] using ih _ (after _ gap)
    · simp only [observe,gap.hit,exactLive,List.filter_cons,↓reduceIte,
        List.map_cons,Function.comp_apply,ih _ (after _ gap.advance)]

namespace Tower
variable (F) {U : Type} (B : ℕ → Type)
    [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (order : ∀ j, List (B j))

/-- Projection to one actual numerical column and its engine decision.
The pair at the requested level is returned before any next update. -/
def view : (k l : ℕ) → l < k → (build F B x y order k).M →
    B (l+1) → (B l → F) × Bool
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | k+1, l, h =>
    if e : l = k then
      e.symm ▸ (fun (m : (build F B x y order (k+1)).M) (u : B (k+1)) =>
        (masked ((build F B x y order k).d.snap m.2).active (m.1 u),
          ((build F B x y order (k+1)).d.snap m).active u))
    else fun m => view k l (by omega) m.2

theorem view_exact (k l : ℕ) (h : l < k) (u : B (l+1)) :
    let v := view F B x y order k l h
    ∀ m, ((order l).find? (nz (v m u).1)).isSome = (v m u).2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro v m
    by_cases e : l = k
    · subst l
      simp only [v,view,↓reduceDIte,build,lift,Device.rise,Engine.step,cache_eq]
    · simpa only [v,view,e,↓reduceDIte] using ih (by omega) m.2

theorem view_safe (k l : ℕ) (h : l < k) (u : B (l+1)) :
    let v := view F B x y order k l h
    let b := build F B x y order k
    ∀ m i j t s, Observed F B x y order k m i j t s → ∀ rest,
      Gap (order l) rest (v m u).1 → Gap (order l) rest (v (b.d.commit m i j t) u).1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro v b m i j t s event rest gap
    by_cases e : l = k
    · subst l
      simp only [v,view,↓reduceDIte] at gap ⊢
      exact event.1 u rest gap
    · simp only [v,view,e,↓reduceDIte] at gap ⊢
      exact ih (by omega) m.2 t.1.1 t.1.2 t.2 s.2 event.2.2 rest gap

theorem probe_phase (k : ℕ) (covers : ∀ j, j < k → ∀ u, u ∈ order j)
    (qs : List (B k × B k)) (m : (build F B x y order k).M)
    (l : ℕ) (h : l < k) (u : B (l+1))
    (want : (build F B x y order k).M → Registry (B k) (build F B x y order k).S →
      B k → B k → Bool) :
    let b := build F B x y order k
    let v := view F B x y order k l h
    let us := requests b.d want qs m (id,b.d.init)
    let out := observe (fun m => (v m u).1) (order l) us
    out.1 = (us.filter Prod.snd).map (fun z => (v z.1 u).2) ∧
      out.2 ≤ (order l).length + (us.filter Prod.snd).length := by
  have run := observed_phase F B x y order k covers qs m
  exact ⟨run.observe_eq want _ _ _ (view_exact F B x y order k l h u)
    (view_safe F B x y order k l h u) _ ⟨[],rfl,by simp⟩,observe_price _ _ _⟩

end Tower
end UMP.Root.UnitStep.Stack
