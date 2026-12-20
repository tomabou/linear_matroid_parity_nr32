import UMP.RootSweepStage

/-!
# Timestamping the actual visits

A timestamp is the number of successful commits preceding a probe.
All failed descents and all failures at the end of a phase contribute.
The observer uses its previous stopping row, even after a successful hit.
-/

namespace UMP.Root.UnitStep.Stack
open Cursor Finset

namespace Stamp

variable {R S T M V F : Type}

def prepend (w : ℕ) (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => w
  | i+1 => p i

theorem sum_prepend (w : ℕ) (p : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (n+1), prepend w p i = w + ∑ i ∈ range n, p i := by
  rw [sum_range_succ']
  exact Nat.add_comm _ _

def prefixAdd (w : ℕ) (p : ℕ → ℕ) (i : ℕ) := (if i = 0 then w else 0) + p i

theorem sum_prefixAdd (w : ℕ) (p : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (n+1), prefixAdd w p i = w + ∑ i ∈ range (n+1), p i := by
  simp [prefixAdd,sum_add_distrib]

section
variable [DecidableEq R]

/-- Add the fixed cost of gathering both factors on a hit, before the
pending count changes. A failed query keeps the old timestamp. -/
def demand (d : Device R S T M) (gather : ℕ) :
    List (R × R) → M → Registry R S → ℕ → ℕ
  | [], _, _ => fun _ => 0
  | (i,j)::qs, m, s =>
    let b := openPair (d.snap m) i j s
    match b.out with
    | none => prefixAdd b.visits (demand d gather qs m b.state)
    | some p => prepend (b.visits + gather)
        (demand d gather qs (d.commit m i j p) b.state)

theorem demand_sum (d : Device R S T M) (gather : ℕ) (qs : List (R × R))
    (m : M) (s : Registry R S) :
    let z := sweep d qs m (d.snap m) s
    ∑ i ∈ range (z.pivots.length+1), demand d gather qs m s i =
      z.visits + gather*z.pivots.length := by
  induction qs generalizing m s with
  | nil => simp [demand,sweep]
  | cons pair qs ih =>
    obtain ⟨i,j⟩ := pair
    simp only [sweep,demand]
    cases (openPair (d.snap m) i j s).out with
    | none => rw [sum_prefixAdd,ih,Nat.add_assoc]
    | some p =>
      simp only [List.length_cons,sum_prepend,ih]
      ring

end
variable [Field F] [DecidableEq F]

def activity (col : M → V → F) : List V → List (M × Bool) → ℕ → ℕ
  | _, [] => fun _ => 0
  | rest, (_,false)::us => activity col rest us
  | rest, (m,true)::us =>
    let q := seek (nz (col m)) rest
    prepend q.visits (activity col q.rest us)

theorem activity_sum (col : M → V → F) (d : Device R S T M)
    (rest : List V) (m : M) (ps : List (Path R T)) :
    ∑ i ∈ range (ps.length+1), activity col rest (snapshots d m ps) i =
      (observe col rest (snapshots d m ps)).2 := by
  induction ps generalizing rest m with
  | nil => simp [snapshots,activity,prepend,observe]
  | cons p ps ih =>
    rcases p with ⟨⟨i,j⟩,t⟩
    simp only [snapshots,activity,observe,List.length_cons,sum_prepend,ih]

end Stamp

namespace Tower

variable (F : Type) [Field F] [DecidableEq F] {U : Type} (B : ℕ → Type)
    [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (order : ∀ j, List (B j))

/-- No size or nonemptiness assumption on the levels. Each lower step
has a copy of every successful pivot, even across a change of dimensions. -/
theorem levels (k : ℕ) (covers : ∀ j, j < k → ∀ u, u ∈ order j) :
    let b := build F B x y order k
    (∃ (K : Type) (_ : Field K) (σ : F →+* K) (r : b.M → B k → B 0 → K)
      (ok : b.M → b.S → Prop) (tr : b.M → B k → B k → b.T → b.S → Prop),
      Model σ b.d r ok b.chain tr) ∧
    ∀ m ps n, Steps b.d b.chain m ps n →
      ∀ j, j ≤ k → 2*ps.length ≤ Fintype.card (B j) := by
  induction k with
  | zero =>
    refine ⟨⟨F,_,_,_,_,_,origin_model F (B 0)⟩,?_⟩
    intro m ps n run j hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact ((origin_model F (B 0)).history run).capacity
  | succ k ih =>
    obtain ⟨⟨K,field,σ,dir,ok,tr,h⟩,limit⟩ := ih (fun j hj => covers j (by omega))
    have top := h.rise (B (k+1)) (order k) (covers k (Nat.lt_succ_self k))
    refine ⟨⟨_,_,_,_,_,_,top⟩,?_⟩
    intro m ps n run j hj
    by_cases last : j = k+1
    · subst j
      exact (top.history run).capacity
    change List (Path (B (k+1)) (Path (B k) (build F B x y order k).T)) at ps
    simp only [build,lift] at run
    have cap := limit _ _ _ run.lower j (by omega)
    rw [List.length_map] at cap
    exact cap

variable (k : ℕ) (qs : List (B k × B k)) (m : (build F B x y order k).M)

def gatherCost := ∑ j : Fin k, 2*(Fintype.card (B j.val) + Fintype.card (B (j.val+1)))

def maskLog (i : ℕ) :=
  let b := build F B x y order k
  let z := phase b.d qs m
  ∑ j : Fin k, ∑ u : B (j.val+1),
    Stamp.activity (fun n => (view F B x y order k j.val j.isLt n u).1)
      (order j.val) (snapshots b.d m z.pivots) i

theorem maskLog_sum :
    let b := build F B x y order k
    let z := phase b.d qs m
    ∑ i ∈ range (z.pivots.length+1), maskLog F B x y order k qs m i =
      ∑ j, ∑ u, (monitor F B x y order k qs m j u).2 := by
  dsimp only [maskLog,monitor]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun u _ => Stamp.activity_sum _ _ _ _ _

/-- The numerical load profile uses the visits of the buffered sweep
and the mask observer on the common snapshot sequence. -/
def loadLog (i : ℕ) :=
  let g := staged F B x y order k
  Stamp.demand g.device (gatherCost B k) qs (g.pack m) (id,g.device.init) i +
    maskLog F B x y order k qs m i

theorem loadLog_sum :
    let b := build F B x y order k
    let z := phase b.d qs m
    ∑ i ∈ range (z.pivots.length+1), loadLog F B x y order k qs m i =
      z.visits + gatherCost B k * z.pivots.length +
        ∑ j, ∑ u, (monitor F B x y order k qs m j u).2 := by
  intro b z
  unfold loadLog
  rw [sum_add_distrib,maskLog_sum]
  congr 1
  let g := staged F B x y order k
  have eq : g.project (phase g.device qs (g.pack m)) = z := (g.phase_spec qs m).1
  rw [← eq]
  exact Stamp.demand_sum _ _ _ _ _

end Tower
end UMP.Root.UnitStep.Stack
