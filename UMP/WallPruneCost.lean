import UMP.WallBandsBill

/-! # Summing the pruned packets on the actual cache traversal

The log records the finite list of packets passed to the panel solver at
each wall. Erasing this observation yields the usual postorder traversal.
The counts cover packet storage, planner and recovery events, the scatter
and the support identifiers. They do not price construction of the graph
or the RAM instructions implementing each event.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream.Prune
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell.TreeBasis
set_option synthInstance.maxSize 4096

variable {n r N : ℕ} {F : Type} [Field F] [DecidableEq F]
    {s : Selection n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))} {make : Packet.Make n r N F}

/-- The hypotheses needed only on cuts reached with valid children.
The extra unit allows a helper vertex or a constant entry. -/
def Sparse (s : Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Frozen.Pivot (Node n r N))) (make : Packet.Make n r N F) : Prop :=
  ∀ H ∈ cuts s Z t j, ∀ prev, ChildrenOK s Z t j ps H prev →
    ∀ i < limit s Z t j H,
      let f := frame s Z t j H prev
      let b := (Bands.prepare f (limit s Z t j H)).get i
      let g := make H prev f (i+1)
      g.size ≤ b.positions.length+1 ∧ g.edges.length ≤ 5*(b.positions.length+1) ∧
        Bands.weight g.col ≤ b.entries.length+1

abbrev Archive (n r N : ℕ) (F : Type) := List (Wall n r N × List (Packet n r N F))

section
variable (s Z t j make)

def batch (H : Wall n r N) (prev : Cache n r N F) (f : Frame n r N F) :=
  let graphs := make H prev f
  (List.range (limit s Z t j H)).map fun i => graphs (i+1)

def run : List (Wall n r N) → Out n r N F × Archive n r N F
  | [] => (⟨fun _ _ => blank,0,0,0,0,0⟩,[])
  | H :: l =>
    let (a,logs) := run l
    let f := frame s Z t j H a.cache
    let graphs := batch s Z t j make H a.cache f
    let values := graphs.map fun g => g.panel s Z t j H
    (⟨fun C => if C = H then fun k => values[k-1]?.getD blank else a.cache C,
       a.slots + values.length,a.rows + f.records.length,a.anchors + f.spokes.length,
       a.wires + f.links.length,a.contacts + f.pairs.length⟩,(H,graphs) :: logs)

theorem erase (l : List (Wall n r N)) :
    (run s Z t j make l).1 = Stream.run s Z t j (Packet.solver s Z t j make) l := by
  induction l with
  | nil => rfl
  | cons H l ih =>
    rw [run,Stream.run,← ih]
    simp only [batch,List.map_map,Function.comp_def,Packet.solver]

def inspect := run s Z t j make (scheduleWalls (cuts s Z t j))

def planner (H : Wall n r N) (g : Packet n r N F) :=
  let z := Planner.sparse g.coeff g.rows g.live g.edges
  let p := g.traversal s Z t j H
  z.firstPops + z.result.pinnedPops + z.result.freePops + z.candidates + p.run.2

end

def total (cost : Wall n r N → Packet n r N F → ℕ) (a : Archive n r N F) :=
  (a.map fun x => (x.2.map (cost x.1)).sum).sum

def edges (a : Archive n r N F) := total (fun _ g => g.edges.length) a
def vertices (a : Archive n r N F) := total (fun _ g => g.size) a
def keys (a : Archive n r N F) := total (fun _ g => Bands.weight g.col) a

theorem planner_le (s : Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (a : Archive n r N F) :
    total (planner s Z t j) a ≤ 2*edges a + 4*vertices a + 6*keys a := by
  have localBound (H : Wall n r N) (gs : List (Packet n r N F)) :
      (gs.map (planner s Z t j H)).sum ≤
        2*(gs.map fun g => g.edges.length).sum + 4*(gs.map fun g => g.size).sum +
          6*(gs.map fun g => Bands.weight g.col).sum := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      have w : planner s Z t j H g ≤ 2*g.edges.length + 4*g.size + 6*Bands.weight g.col :=
        g.work s Z t j H
      simp only [List.map_cons,List.sum_cons]
      omega
  induction a with
  | nil => simp [edges,vertices,keys,total]
  | cons x a ih =>
    have b := localBound x.1 x.2
    simp only [edges,vertices,keys,total,List.map_cons,List.sum_cons] at ih ⊢
    omega

omit [DecidableEq F] in
/-- The multipliers charge one copy of the graph on top of Packet.work.
Use the scatter volume once for the entire range, including empty slots. -/
theorem batch_le (thin : Sparse s Z t j ps make) {H : Wall n r N}
    (cut : H ∈ cuts s Z t j) {prev : Cache n r N F}
    (valid : ChildrenOK s Z t j ps H prev) :
    let f := frame s Z t j H prev
    let gs := batch s Z t j make H prev f
    3*(gs.map fun g => g.edges.length).sum + 5*(gs.map fun g => g.size).sum +
      7*(gs.map fun g => Bands.weight g.col).sum ≤
      40*f.records.length + 14*(f.pairs.length + f.spokes.length + f.links.length) +
        27*limit s Z t j H := by
  intro f gs
  let l := limit s Z t j H
  let z := Bands.prepare f l
  let p := fun i => make H prev f (i+1)
  have b : (∑ i ∈ range l, (3*(p i).edges.length + 5*(p i).size + 7*Bands.weight (p i).col)) ≤
      ∑ i ∈ range l, (20*(z.get i).positions.length + 7*(z.get i).entries.length + 27) := by
    apply sum_le_sum
    intro i m
    obtain ⟨v,e,w⟩ := thin H cut prev valid i (mem_range.mp m)
    change (p i).size ≤ (z.get i).positions.length + 1 at v
    change (p i).edges.length ≤ 5*((z.get i).positions.length + 1) at e
    change Bands.weight (p i).col ≤ (z.get i).entries.length + 1 at w
    omega
  have formula (φ : Packet n r N F → ℕ) :
      (gs.map φ).sum = ∑ i ∈ range l, φ (p i) := by
    change (((List.range l).map p).map φ).sum = _
    rw [List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    rfl
  obtain ⟨positions,entries⟩ := Bands.volume f l
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul] at b
  rw [formula,formula,formula]
  dsimp only [z,l] at *
  omega

variable {A : PairMatrix F r n} {k : ℕ}
    {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}

/-- Correctness of the suffix cache is derived for the same recursion.
No estimate on packets returned for malformed arguments is needed. -/
theorem bills (models : Packet.Models s Z t j (ds.map Step2.pivot) make)
    (thin : Sparse s Z t j (ds.map Step2.pivot) make)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    {l : List (Wall n r N)} (order : l.Pairwise (fun U V => ¬ U ⊂ V))
    (closed : ∀ J ∈ l, J ∈ cuts s Z t j ∧ ∀ C ∈ cuts s Z t j, C ⊂ J → C ∈ l) :
    let z := run s Z t j make l
    3*edges z.2 + 5*vertices z.2 + 7*keys z.2 ≤
      40*z.1.rows + 14*(z.1.contacts + z.1.anchors + z.1.wires) + 27*z.1.slots := by
  induction l with
  | nil => simp [run,edges,vertices,keys,total]
  | cons H l ih =>
    obtain ⟨first,pw⟩ := List.pairwise_cons.mp order
    obtain ⟨cut,under⟩ := closed H List.mem_cons_self
    have tail : ∀ K ∈ l, K ∈ cuts s Z t j ∧ ∀ C ∈ cuts s Z t j, C ⊂ K → C ∈ l := by
      intro K mk
      obtain ⟨m,w⟩ := closed K (.tail _ mk)
      refine ⟨m,fun C mc sub => ?_⟩
      exact (List.mem_cons.mp (w C mc sub)).resolve_left
        (fun eq => first K mk (eq ▸ sub))
    have valid : ChildrenOK s Z t j (ds.map Step2.pivot) H (run s Z t j make l).1.cache := by
      rw [erase,cache_eq]
      have c := scheduleLog_contacts h good bound hit
      intro C ch
      exact ((models.within c).correct c good bound hit).induct pw tail C
        ((List.mem_cons.mp (under _ ch.1 ch.2.1)).resolve_left
          (Finset.ssubset_iff_subset_ne.mp ch.2.1).2)
    have bill := batch_le thin cut valid
    have paid := ih pw tail
    have len (prev : Cache n r N F) (f : Frame n r N F) :
        (batch s Z t j make H prev f).length = limit s Z t j H := by
      simp [batch]
    rw [run]
    simp only [edges,vertices,keys,total,List.map_cons,List.sum_cons,List.length_map,len]
      at paid bill ⊢
    omega

/-- On an actual short hit, all stored packet graphs, planner events,
support IDs and scatter descriptors together have linear area. -/
theorem certified
    (models : Packet.Models s Z t j (ds.map Step2.pivot) make)
    (sparse : Sparse s Z t j (ds.map Step2.pivot) make)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (lo : 2 ≤ j) (short : j < longLayer r) :
    let z := inspect s Z t j make
    z.1 = Packet.tabulate s Z t j make ∧
    total (planner s Z t j) z.2 ≤ 2*edges z.2 + 4*vertices z.2 + 6*keys z.2 ∧
    edges z.2 + vertices z.2 + keys z.2 + total (planner s Z t j) z.2 +
      Bands.scatterSize z.1 + Bands.identifiers s Z t j z.1 ≤ 450*(n*r) := by
  let z := inspect s Z t j make
  have eq : z.1 = Packet.tabulate s Z t j make := erase s Z t j make _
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
  have ids : Bands.identifiers s Z t j z.1 ≤ 10*(n*r) := by
    obtain ⟨_,_,p,q⟩ := stored
    unfold Bands.identifiers
    omega
  obtain ⟨all,_,order⟩ := schedule_spec (cuts s Z t j)
  have mem (J) : J ∈ scheduleWalls (cuts s Z t j) ↔ J ∈ cuts s Z t j := by
    rw [← List.mem_toFinset,all]
  have paid := bills models sparse h good bound hit order
    (fun J m => ⟨(mem J).mp m,fun C w _ => (mem C).mpr w⟩)
  change 3*edges z.2 + 5*vertices z.2 + 7*keys z.2 ≤
    40*z.1.rows + 14*(z.1.contacts + z.1.anchors + z.1.wires) + 27*z.1.slots at paid
  have cap := slots.trans (min_le_left _ _)
  have bill := planner_le s Z t j z.2
  refine ⟨eq,bill,?_⟩
  change edges z.2 + vertices z.2 + keys z.2 + total (planner s Z t j) z.2 +
    Bands.scatterSize z.1 + Bands.identifiers s Z t j z.1 ≤ _
  unfold Bands.scatterSize
  omega

end UMP.HI.PhaseLink.Reduced.Static.Stream.Prune
