import UMP.HIWallBuild
import UMP.HIWallAnchor
import UMP.HIWallVolume

/-!
# Bottom-up tabulation of the positive walls in a logged phase

A call at one wall accepts the already tabulated child panels, and
returns a function of length. Each positive length up to the number
of local pairs has one evaluation slot. The counter measures only
the slots actually materialized, not the instructions in a slot.
-/
namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell.ChainWidth
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : ↥(maxima s Z t j)} {C K : Finset (Node n r N)}
    {q : Node n r N × Node n r N} {b : Bool}

namespace Static
abbrev Wall (n r N : ℕ) := Finset (Node n r N)
abbrev Entry (n r N : ℕ) (F : Type) := WallPanel (Node n r N ⊕ Node n r N) F n
abbrev Cache (n r N : ℕ) (F : Type) := Wall n r N → ℕ → Entry n r N F
abbrev Step (n r N : ℕ) (F : Type) := Wall n r N → Cache n r N F → ℕ → Entry n r N F

def capacity (J : Wall n r N) := (localSupport univ J).card

def blank : Entry n r N F := ⟨[],fun _ => 0⟩

def build (step : Step n r N F) : List (Wall n r N) → Cache n r N F × ℕ
  | [] => (fun _ _ => blank,0)
  | J :: l =>
    let prev := build step l
    let single := step J prev.1
    let values := (List.range (capacity J)).map fun i => single (i+1)
    (fun C => if C = J then fun k => values[k-1]?.getD blank else prev.1 C,
      prev.2 + values.length)

def key (J : Wall n r N) : ℕ ×ₗ List ℕ := toLex (J.card,wallKey J)

theorem key_inj : Function.Injective (key (n := n) (r := r) (N := N)) := by
  intro U V h
  exact wallKey_inj (congrArg (fun a : ℕ ×ₗ List ℕ => (ofLex a).2) h)

private def ranked {X Y : Type} [LinearOrder Y] (d : X → Y) (inj : Function.Injective d)
    (S : Finset X) :=
  let := LinearOrder.lift' d inj
  S.sort (· ≥ ·)

private theorem ranked_spec {X Y : Type} [DecidableEq X] [LinearOrder Y] (d : X → Y)
    (inj : Function.Injective d) (S : Finset X) :
    (ranked d inj S).toFinset = S ∧ (ranked d inj S).Nodup ∧
      (ranked d inj S).Pairwise (fun u v => d v ≤ d u) := by
  let := LinearOrder.lift' d inj
  exact ⟨S.sort_toFinset (· ≥ ·),S.sort_nodup (· ≥ ·),S.pairwise_sort (· ≥ ·)⟩

def scheduleWalls (D : Finset (Wall n r N)) := ranked key key_inj D

theorem schedule_spec (D : Finset (Wall n r N)) :
    (scheduleWalls D).toFinset = D ∧ (scheduleWalls D).Nodup ∧
      (scheduleWalls D).Pairwise (fun U V => ¬ U ⊂ V) := by
  obtain ⟨eq,nd,pw⟩ := ranked_spec key key_inj D
  refine ⟨eq,nd,pw.imp ?_⟩
  intro U V le h
  have a : key U < key V := Prod.Lex.left _ _ (card_lt_card h)
  exact (not_le.mpr a) le

variable {step : Step n r N F}

theorem build_at {J : Wall n r N} {l : List (Wall n r N)} {k : ℕ}
    (lo : 0 < k) (hi : k ≤ capacity J) :
    (build step (J :: l)).1 J k = step J (build step l).1 k := by
  have h : k-1 < (List.range (capacity J)).length := by simp; omega
  simp [build,List.getElem?_eq_getElem h,Nat.sub_add_cancel lo]

theorem build_prev {J : Wall n r N} {l : List (Wall n r N)}
    (ne : C ≠ J) : (build step (J :: l)).1 C = (build step l).1 C := by
  simp [build,ne]

theorem build_charge {l : List (Wall n r N)} (nd : l.Nodup) :
    (build step l).2 = ∑ J ∈ l.toFinset, capacity J := by
  induction l with
  | nil => simp [build]
  | cons J l ih =>
    obtain ⟨ne,dist⟩ := List.nodup_cons.mp nd
    simp only [build,List.length_map,List.length_range,List.toFinset_cons,ih dist,
      sum_insert (show J ∉ l.toFinset by simpa),add_comm]

def CorrectAt (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Frozen.Pivot (Node n r N))) (J : Wall n r N)
    (row : ℕ → Entry n r N F) :=
  ∀ k, 0 < k → k ≤ capacity J →
    (row k).Valid (localSupport univ J) k (Named.LocalTest s Z t j ps J)

/-- Only direct child rows can be presumed valid. No global stage or
documentation of a particular successful proposal is given to the step. -/
def CorrectStep (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Frozen.Pivot (Node n r N))) (step : Step n r N F) :=
  ∀ J ∈ cuts s Z t j, ∀ prev : Cache n r N F,
    (∀ C, ExternalBuds.Child ((setup s Z N).frozen t j).positivePart J C →
      CorrectAt s Z t j ps C (prev C)) →
    CorrectAt s Z t j ps J (step J prev)

theorem CorrectStep.induct (a : CorrectStep s Z t j ps step)
    {l : List (Wall n r N)} (order : l.Pairwise (fun U V => ¬ U ⊂ V))
    (closed : ∀ J ∈ l, J ∈ cuts s Z t j ∧ ∀ C ∈ cuts s Z t j, C ⊂ J → C ∈ l) :
    ∀ J ∈ l, CorrectAt s Z t j ps J ((build step l).1 J) := by
  induction l with
  | nil => simp
  | cons J l ih =>
    obtain ⟨first,pw⟩ := List.pairwise_cons.mp order
    have tail := ih pw (by
      intro K mk
      obtain ⟨m,w⟩ := closed K (List.mem_cons_of_mem _ mk)
      refine ⟨m,fun C mc sub => ?_⟩
      exact (List.mem_cons.mp (w C mc sub)).resolve_left
        (fun eq => first K mk (eq ▸ sub)))
    intro K mk
    by_cases eq : K = J
    · subst K
      obtain ⟨m,w⟩ := closed _ List.mem_cons_self
      intro k lo hi
      rw [build_at lo hi]
      apply a J m (build step l).1 _ k lo hi
      intro C child
      exact tail C ((List.mem_cons.mp (w C child.1 child.2.1)).resolve_left
        (Finset.ssubset_iff_subset_ne.mp child.2.1).2)
    · rw [build_prev eq]
      exact tail K ((List.mem_cons.mp mk).resolve_left eq)

def output (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (step : Step n r N F) : WallOutput s Z t j × ℕ :=
  let z := build step (scheduleWalls (cuts s Z t j))
  (fun H => z.1 H.val,z.2)

theorem CorrectStep.all (a : CorrectStep s Z t j ps step) :
    ∀ J ∈ cuts s Z t j, CorrectAt s Z t j ps J
      ((build step (scheduleWalls (cuts s Z t j))).1 J) := by
  obtain ⟨eq,_,ord⟩ := schedule_spec (cuts s Z t j)
  have mem (J) : J ∈ scheduleWalls (cuts s Z t j) ↔ J ∈ cuts s Z t j := by
    rw [← List.mem_toFinset,eq]
  exact fun J hj => a.induct ord (fun K m => ⟨(mem K).mp m,fun C h _ => (mem C).mpr h⟩)
    J ((mem J).mpr hj)

theorem CorrectStep.local_output (a : CorrectStep s Z t j ps step) :
    (output s Z t j step).1.Local ps := by
  intro H k lo hi
  exact a.all H.val (mem_filter.mp H.property).1 k lo (le_trans hi (min_le_left _ _))

variable [DecidableEq F] {k : ℕ} {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}

theorem output_charge (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (step : Step n r N F) : (output s Z t j step).2 ≤ n*j := by
  obtain ⟨eq,nd,_⟩ := schedule_spec (cuts s Z t j)
  change (build step _).2 ≤ _
  rw [build_charge nd,eq]
  exact logged_total_volume h good bound hit

end Static
end UMP.HI.PhaseLink.Reduced
