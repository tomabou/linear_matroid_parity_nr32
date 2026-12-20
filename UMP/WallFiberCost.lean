import UMP.WallFiberCached

/-! # Preprocessing and column-filter charges on the shared port lists

These are representative-table requests, list visits, and mask tests. A
request is counted regardless of success. In particular there is no
assumption that hashing a structural port is a constant-time operation.
The forest traversal's own operations and the separate witness arrays
are accounted for independently. -/
namespace UMP.Shell.Chain.Probe.Sweep.Fold
open TreeBasis TreeTransfer TreeTransfer.Twins Beta HubCut
variable {K : Type} [DecidableEq K] [Hashable K] {m : ℕ}

/-- Count one membership test and, on a miss, an insertion. -/
def retainRequests : List K → ℕ
  | [] => 0
  | x::xs => retainRequests xs + 1 + if (retain xs).1.contains x then 0 else 1

theorem retainRequests_eq (xs : List K) :
    retainRequests xs = xs.length + (retain xs).2.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [retainRequests,retain,ih]
    by_cases e : (retain xs).1.contains x
    · simp only [e,ite_true,List.length_cons]
      omega
    · simp only [ite_eq_right e,List.length_cons]
      omega

/-- One key read per position, retain requests, and attaching the
surviving names in precisely the same order as the reference list. -/
def nameVisits (key : Position m → K) :=
  let xs := (positions m).map key
  xs.length + retainRequests xs + (retain xs).2.length

theorem nameVisits_le (key : Position m → K) :
    nameVisits key ≤ 4*(2*m+2) := by
  have len : (positions m).length = 2*m+2 := by simp [positions]; omega
  have h := count_keys key
  simp only [nameVisits,retainRequests_eq,(retain_spec _).2,List.length_map]
  rw [keys,List.length_attach,names] at h
  omega

/-- For each position, compute the key and perform one bucket read and
one insertion into the first-copy dictionary. -/
def copyVisits (key : Position m → K) :=
  3*((positions m).map (fun y => (key y,y))).length

omit [DecidableEq K] [Hashable K] in
theorem copyVisits_eq (key : Position m → K) : copyVisits key = 3*(2*m+2) := by
  simp [copyVisits,positions]; omega

variable {F : Type} [Field F] [DecidableEq F]
    (key : Position m → K) (allow live : Position m → Bool)
    (B : Position m → Position m → F) (es : List (K × K))

/-- The index prepares two names and two representatives. The loaded
transfer prepares another two names, a row group, a column read map
and the column hash. Include a further representative map for coding
the witness array, two representative reads per candidate, the
extra-row scan, one read and one insertion per column in the memo,
and the visit, representative and mask reads on every filter candidate.
The support-builder cost itself is in the separate field b.work. -/
def warmVisits :=
  let rk := rowKey key allow live
  let b := index key allow live B es
  let cs := fastKeys key
  2*nameVisits key + 2*nameVisits rk + 4*copyVisits key + 2*copyVisits rk +
  2*(Fiber.tries es).length + (positions m).length + 2*cs.length +
  3*(cs.map fun x => (b.cols x).length).sum

theorem warmVisits_le (cov : ∀ y x, B y x ≠ 0 → allow y = true ∧ (key (swap y),key x) ∈ es) :
    warmVisits key allow live B es ≤ 37*(2*m+2) + 10*es.length := by
  have tests := (index_spec key allow live B es cov).2.2.2.2
  have c := nameVisits_le key
  have r := nameVisits_le (rowKey key allow live)
  have nc := count_keys key
  have len : (positions m).length = 2*m+2 := by simp [positions]; omega
  simp only [warmVisits,fastKeys_eq,copyVisits_eq,Fiber.tries_length]
  omega
end UMP.Shell.Chain.Probe.Sweep.Fold

namespace UMP.Shell.Chain.Probe.Sweep
open Finset
variable {F K : Type} [Field F] [DecidableEq F] [DecidableEq K] [Hashable K]
    {m : ℕ} (key : Position m → K) (M : Matrix (Position m) (Position m) F)
    (g : Position m → ℕ) (h : ℕ) (live : ℕ → Position m → Bool)
    (arcs : ℕ → List (K × K))

def warmVisits (l : ℕ) :=
  ∑ i ∈ range l, let f := h+1+i
    Fold.warmVisits key (Fold.allowed g h f) (live f) (panel M g h f) (arcs i)

theorem warmVisits_le (l : ℕ)
    (covered : ∀ i < l, ∀ y x, panel M g h (h+1+i) y x ≠ 0 →
      (key (swap y),key x) ∈ arcs i) :
    warmVisits key M g h live arcs l ≤
      37*l*(2*m+2) + 10*(∑ i ∈ range l, (arcs i).length) := by
  rw [warmVisits]
  refine (sum_le_sum (s := range l)
    (g := fun i => 37*(2*m+2) + 10*(arcs i).length) ?_).trans ?_
  · intro i hi
    apply Fold.warmVisits_le
    intro y x nz
    refine ⟨?_,covered _ (mem_range.mp hi) y x nz⟩
    unfold panel at nz
    split at nz
    · exact decide_eq_true (by assumption)
    · exact (nz rfl).elim
  · rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum]
    exact le_of_eq (by ring)

end UMP.Shell.Chain.Probe.Sweep

namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Probe.Sweep Stream.Bands
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {k : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))}
variable {A : PairMatrix F r n} {x y : Node n r N}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

attribute [local instance] fiberEq fiberHash

section
variable (s Z t j H prev)

/-- A computable upper charge requiring no replay of the masks. -/
def warmCost (l : ℕ) :=
  let f := Stream.frame s Z t j H prev
  37*l*(2*(table s Z t j H prev).length+2) +
    20*(f.pairs.length+f.spokes.length+f.links.length)

omit [DecidableEq F] in
theorem warmCost_le (l : ℕ) :
    warmCost s Z t j H prev l ≤
      100*l*(2*(table s Z t j H prev).length+2) +
      100*(arcs (Stream.frame s Z t j H prev)).length := by
  unfold warmCost
  rw [arcs_length]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  · omega
end

theorem warmVisits_le (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (live : ℕ → PointAt s Z t j H prev → Bool) (l : ℕ) :
    let ys := table s Z t j H prev
    let M := ordinaryTable s Z t j H (ds.map Step2.pivot) ys
    let g := recoveryGrade s Z t j H (2*t.tick H+1) ys
    let key := foldKey s Z t j H prev
    Probe.Sweep.warmVisits key M g (t.tick H) live (foldArcs s Z t j H prev l) l ≤
      warmCost s Z t j H prev l := by
  intro ys M g key
  have paid := Probe.Sweep.warmVisits_le key M g (t.tick H) live
    (foldArcs s Z t j H prev l) l (fun _ hi => foldArcs_hit h good bound hit cut valid hi)
  refine paid.trans (Nat.add_le_add le_rfl ?_)
  exact (Nat.mul_le_mul_left 10 (foldArcs_length s Z t j H prev l)).trans (by
    rw [← mul_assoc]; exact le_rfl)

end UMP.HI.PhaseLink.Reduced.Static.Join
