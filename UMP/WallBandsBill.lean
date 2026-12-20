import UMP.WallBandsPass

/-! # Wall-wide and hit-wide charging on the actual cache traversal

The archive of tapes is an observation. Erasing it gives the existing
packet solver exactly, including the order of table updates. The sums
refer to this one sequence of arrays. No bound on the time to implement
the address and recovery callbacks, or hash operations, is used.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
open Dictionary Config Cover Finset Augment Peel Reverse
set_option synthInstance.maxSize 4096

variable {n r N : ℕ} {F : Type} [Field F] [DecidableEq F]
    {s : Selection n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F}

abbrev Archive (n r N : ℕ) (F : Type) := List (Wall n r N × Tape n r N F)

section
variable (s Z t j) (u : Plan n r N F)

def run : List (Wall n r N) → Out n r N F × Archive n r N F
  | [] => (⟨fun _ _ => blank,0,0,0,0,0⟩,[])
  | H :: l =>
    let (a,logs) := run l
    let f := frame s Z t j H a.cache
    let z := stages s Z t j H a.cache u f
    let vals := (List.range (limit s Z t j H)).map fun i =>
      (atSlot z i).packet.panel s Z t j H
    (⟨fun C => if C = H then fun k => vals[k-1]?.getD blank else a.cache C,
       a.slots + vals.length,a.rows + f.records.length,a.anchors + f.spokes.length,
       a.wires + f.links.length,a.contacts + f.pairs.length⟩,(H,z) :: logs)

theorem erase (l : List (Wall n r N)) :
    (run s Z t j u l).1 =
      Stream.run s Z t j (Packet.solver s Z t j (make s Z t j u)) l := by
  induction l with
  | nil => rfl
  | cons H l ih =>
    rw [run,Stream.run,← ih]
    simp only [Packet.solver,make,Nat.add_sub_cancel]

def total (f : Wall n r N → Stage n r N F → ℕ) (a : Archive n r N F) :=
  (a.map fun x => ∑ i ∈ range (limit s Z t j x.1), f x.1 (atSlot x.2 i)).sum

theorem bills (l : List (Wall n r N)) :
    let z := run s Z t j u l
    total s Z t j (Stage.charge s Z t j) z.2 ≤
      142*z.1.rows + 340*(z.1.contacts+z.1.anchors+z.1.wires) + 116*z.1.slots := by
  induction l with
  | nil => simp [run,total]
  | cons H l ih =>
    have paid := stage_cost s Z t j H (run s Z t j u l).1.cache u
      (frame s Z t j H (run s Z t j u l).1.cache)
    rw [run]
    simp only [total,List.map_cons,List.sum_cons,List.length_map,List.length_range] at ih ⊢
    omega

theorem graph_and_planner (a : Archive n r N F) :
    total s Z t j (fun _ e => e.graphSize) a + total s Z t j (Stage.planner s Z t j) a ≤
      total s Z t j (Stage.charge s Z t j) a := by
  induction a with
  | nil => simp [total]
  | cons x l ih =>
    have bound :
        (∑ i ∈ range (limit s Z t j x.1), (atSlot x.2 i).graphSize) +
        (∑ i ∈ range (limit s Z t j x.1), (atSlot x.2 i).planner s Z t j x.1) ≤
        ∑ i ∈ range (limit s Z t j x.1), (atSlot x.2 i).charge s Z t j x.1 := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun i _ => by unfold Stage.charge; omega
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

def inspect := run s Z t j u (scheduleWalls (cuts s Z t j))

/-- Directed descriptor count, before any assignments are filtered. -/
def scatterSize (a : Out n r N F) :=
  2*a.rows + 4*(a.contacts + a.anchors + a.wires)

/-- Real support IDs in the final cache and the shared tables. -/
def identifiers (a : Out n r N F) :=
  (∑ H ∈ cuts s Z t j, Records.supportSize H (a.cache H)) +
  (∑ H ∈ cuts s Z t j, Records.tableSize s Z t j H a.cache)

end

variable {A : PairMatrix F r n} {u : Plan n r N F} {k : ℕ}
    {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}

/-- Includes all graphs, all successful and failed candidates, transfer
outputs, all physical scatter entries, and the stored IDs. The only solver
hypothesis here is the original semantic model at this hit. -/
theorem certified
    (models : Packet.Models s Z t j (ds.map Step2.pivot) (make s Z t j u))
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (lo : 2 ≤ j) (short : j < longLayer r) :
    let z := inspect s Z t j u
    z.1 = Packet.tabulate s Z t j (make s Z t j u) ∧
    total s Z t j (fun _ e => e.graphSize) z.2 + total s Z t j (Stage.planner s Z t j) z.2 ≤
      total s Z t j (Stage.charge s Z t j) z.2 ∧
    total s Z t j (Stage.charge s Z t j) z.2 + scatterSize z.1 +
      identifiers s Z t j z.1 ≤ 6600*(n*r) := by
  let z := inspect s Z t j u
  have eq : z.1 = Packet.tabulate s Z t j (make s Z t j u) :=
    erase s Z t j u _
  obtain ⟨_,stored,slots,wires,rows,anchors,pairs⟩ := models.tabulated h good bound hit
  rw [← eq] at stored slots wires rows anchors pairs
  have layer : 2*j+1 ≤ (r-1).sqrt := by unfold longLayer at short; omega
  have le := Nat.sqrt_le_self (r-1)
  have small : 2*(n*j) ≤ n*r := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left n (by omega)
  have sq : n*j^2 ≤ n*r := by
    rw [sq]
    exact Nat.mul_le_mul_left n ((Nat.le_sqrt.mp (show j ≤ (r-1).sqrt by omega)).trans
      (Nat.sub_le _ _))
  have ids : identifiers s Z t j z.1 ≤ 10*(n*r) := by
    obtain ⟨_,_,p,q⟩ := stored
    unfold identifiers
    omega
  have bill := bills s Z t j u (scheduleWalls (cuts s Z t j))
  change total s Z t j (Stage.charge s Z t j) z.2 ≤
    142*z.1.rows + 340*(z.1.contacts+z.1.anchors+z.1.wires) + 116*z.1.slots at bill
  have cap := slots.trans (min_le_left _ _)
  refine ⟨eq,graph_and_planner _ _ _ _ _,?_⟩
  change total s Z t j (Stage.charge s Z t j) z.2 + scatterSize z.1 +
    identifiers s Z t j z.1 ≤ _
  unfold scatterSize
  omega

end UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
