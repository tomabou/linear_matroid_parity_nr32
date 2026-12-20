import UMP.WallFiberFinal

/-! # Coupling all measured wall operations to the installed dictionary

A child's records are obtained from the recursive call on the schedule
suffix. Only the observed hit is assumed. The graph and all bound proofs
use the very same cache, including on an empty terminal menu.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream.Prune
open Dictionary Config Cover Finset Augment Peel Reverse Layers
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))}
variable {A : PairMatrix F r n} {x y : Node n r N}
    {k : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

section
variable (s Z t j ps)

def integrated : List (Wall n r N) → (Out n r N F × Archive n r N F) × ℕ
  | [] => ((⟨fun _ _ => blank,0,0,0,0,0⟩,[]),0)
  | H :: l =>
    let old := integrated l
    let a := old.1.1
    let f := frame s Z t j H a.cache
    let z := Join.finalBatch s Z t j H a.cache ps f
    let values := z.1.map fun g => g.panel s Z t j H
    ((⟨fun C => if C = H then fun k => values[k-1]?.getD blank else a.cache C,
       a.slots + values.length,a.rows + f.records.length,a.anchors + f.spokes.length,
       a.wires + f.links.length,a.contacts + f.pairs.length⟩,(H,z.1) :: old.1.2),old.2+z.2)

def integratedHit : (WallOutput s Z t j × ℕ) × ℕ × ℕ :=
  let z := integrated s Z t j ps (scheduleWalls (cuts s Z t j))
  ((fun H => z.1.1.cache H.val,z.1.1.slots),volume s Z t j z.1,z.2)
end

theorem integrated_spec (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    {l : List (Wall n r N)} (order : l.Pairwise (fun U V => ¬ U ⊂ V))
    (closed : ∀ J ∈ l, J ∈ cuts s Z t j ∧ ∀ C ∈ cuts s Z t j, C ⊂ J → C ∈ l) :
    let log := ds.map Step2.pivot
    let a := integrated s Z t j log l
    a.1 = run s Z t j (Join.foldSweep s Z t j log) l ∧
      a.2 ≤ (500+4000*j)*(a.1.1.rows+a.1.1.slots) +
        7000*(a.1.1.contacts+a.1.1.anchors+a.1.1.wires) := by
  induction l with
  | nil => simp [integrated,run]
  | cons H l ih =>
    obtain ⟨first,pw⟩ := List.pairwise_cons.mp order
    obtain ⟨cut,under⟩ := closed H List.mem_cons_self
    have tail : ∀ K ∈ l, K ∈ cuts s Z t j ∧ ∀ C ∈ cuts s Z t j, C ⊂ K → C ∈ l := by
      intro K mk
      obtain ⟨m,w⟩ := closed K (.tail _ mk)
      refine ⟨m,fun C mc sub => ?_⟩
      exact (List.mem_cons.mp (w C mc sub)).resolve_left
        (fun eq => first K mk (eq ▸ sub))
    let log := ds.map Step2.pivot
    let a := integrated s Z t j log l
    obtain ⟨eq,paid⟩ := ih pw tail
    have valid : ChildrenOK s Z t j log H a.1.1.cache := by
      unfold a log
      rw [eq,erase,cache_eq]
      have c := scheduleLog_contacts h good bound hit
      have ok := Join.foldSweep_models h good bound hit
      intro C ch
      exact ((ok.within c).correct c good bound hit).induct pw tail C
        ((List.mem_cons.mp (under _ ch.1 ch.2.1)).resolve_left
          (Finset.ssubset_iff_subset_ne.mp ch.2.1).2)
    obtain ⟨graphs,bill⟩ := Join.finalBatch_spec h good bound hit cut valid
    dsimp only [log,a] at graphs bill
    dsimp only [integrated]
    constructor
    · rw [graphs,run,← eq]
    · rw [graphs]
      simp only [batch,List.length_map,List.length_range]
      refine (Nat.add_le_add paid bill).trans ?_
      exact le_of_eq (by ring)

private theorem price {a b c d e : ℕ} (lo : 2 ≤ j) (short : j < longLayer r)
    (slots : b ≤ n*j) (rows : a ≤ 5*(n*j)) (contacts : 2*c ≤ 25*(n*r))
    (anchors : d ≤ 5*(n*j)) (wires : e ≤ a) :
    (500+4000*j)*(a+b) + 7000*(c+d+e) ≤ 200000*(n*r) := by
  have layer : 2*j+1 ≤ (r-1).sqrt := by unfold longLayer at short; omega
  have sq : j*j ≤ r := (Nat.le_sqrt.mp (show j ≤ (r-1).sqrt by omega)).trans (Nat.sub_le _ _)
  have jr : n*j ≤ n*r := Nat.mul_le_mul_left _ (by have := Nat.sqrt_le_self (r-1); omega)
  have main : (500+4000*j)*(a+b) ≤ 27000*(n*r) := by
    calc
      _ ≤ 4500*j*(6*(n*j)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 27000*(n*(j*j)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sq)
  omega

theorem integratedHit_spec (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (lo : 2 ≤ j) (short : j < longLayer r) :
    let log := ds.map Step2.pivot
    let z := integratedHit s Z t j log
    (z.1,z.2.1) = survey s Z t j (Join.foldSweep s Z t j log) ∧
      z.2.1 ≤ 450*(n*r) ∧ z.2.2 ≤ 200000*(n*r) := by
  obtain ⟨all,_,order⟩ := schedule_spec (cuts s Z t j)
  have mem (J) : J ∈ scheduleWalls (cuts s Z t j) ↔ J ∈ cuts s Z t j := by
    rw [← List.mem_toFinset,all]
  obtain ⟨eq,bill⟩ := integrated_spec h good bound hit order
    (fun J m => ⟨(mem J).mp m,fun C w _ => (mem C).mpr w⟩)
  dsimp only [integratedHit]
  refine ⟨by rw [eq];rfl,?_,?_⟩
  · rw [eq]
    exact foldSweep_volume h good bound hit lo short
  · rw [eq] at bill
    obtain ⟨_,_,slots,wires,rows,anchors,contacts⟩ :=
      (Join.foldSweep_models h good bound hit).tabulated h good bound hit
    rw [erase] at bill
    exact bill.trans (price lo short (slots.trans (min_le_left _ _)) rows contacts anchors wires)

end UMP.HI.PhaseLink.Reduced.Static.Stream.Prune
