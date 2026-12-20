import UMP.WallPacketReduce

/-! # Installing a local graph constructor into the same phase

Only the graph and paths are supplied to the deterministic forest routine.
The constructor receives the finite parent records, wires and oriented
cross-unit addresses before building its stage graphs. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Packet
open Dictionary Config Cover Finset Augment Peel Reverse
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}

abbrev Make (n r N : ℕ) (F : Type) :=
  Wall n r N → Cache n r N F → Stream.Frame n r N F → ℕ → Packet n r N F

def solver (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F) (j : ℕ)
    (make : Make n r N F) : Stream.Solver n r N F :=
  fun H prev f =>
    let graphs := make H prev f
    fun k => (graphs k).panel s Z t j H

def Models (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Frozen.Pivot (Node n r N))) (make : Make n r N F) :=
  ∀ H ∈ cuts s Z t j, ∀ prev, ChildrenOK s Z t j ps H prev →
    ∀ k, 0 < k → k ≤ limit s Z t j H →
      (make H prev (Stream.frame s Z t j H prev) k).Represents s Z t j ps H prev k

variable {make : Make n r N F}

theorem Models.within (models : Models s Z t j ps make) (c : Contacts h t j ps) :
    WithinLimit s Z t j ps (Stream.invoke s Z t j (solver s Z t j make)) := by
  intro H cut prev valid k lo hi
  exact (models H cut prev valid k lo hi).valid c cut valid lo

def tabulate (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (make : Make n r N F) :=
  Stream.run s Z t j (solver s Z t j make) (scheduleWalls (cuts s Z t j))

theorem Models.tabulated {k : ℕ} {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}
    (models : Models s Z t j (ds.map Step2.pivot) make)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y) :
    let a := tabulate s Z t j make
    let root : WallOutput s Z t j := fun H => a.cache H.val
    root.Local (ds.map Step2.pivot) ∧ StorageBound s Z t j a.cache ∧
    a.slots ≤ min (n*j) (r*j + 2*(2*n+r+2*(N+1))) ∧
    a.wires ≤ a.rows ∧ a.rows ≤ 5*(n*j) ∧ a.anchors ≤ 5*(n*j) ∧
    2*a.contacts ≤ 25*(n*r) := by
  have c := scheduleLog_contacts h good bound hit
  exact Stream.certified c good bound hit (models.within c)

end UMP.HI.PhaseLink.Reduced.Static.Packet

namespace UMP.HI.Face.Stair.Logged.Compact
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Static.Packet
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ} {A : PairMatrix F r n}

abbrev Graphs (F : Type) (n r : ℕ) :=
  Selection n → Finset (Fin r) → ℕ → State (Name n r) F →
    List (Frozen.Pivot (Name n r)) → Make n r (2*n+r) F

def install (graph : Graphs F n r) : Rule F n r := fun s Z j t ps =>
  Static.Stream.invoke s Z t j (solver s Z t j (graph s Z j t ps))

def ModelsAtHits (A : PairMatrix F r n) (graph : Graphs F n r) : Prop :=
  ∀ {s : Selection n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z} {a : ℕ}
    {t : State (Name n r) F} {ds : List (Step2 (Name n r))} {x y : Name n r},
    2 ≤ a → a < longLayer r →
    ∀ h : Completed A s Z, Stored.unpack T = fundamental h → Ready A a s →
      (scheduleLog T (2*n+r) (a+1)).1 = .hit (t,ds) a x y →
      Models s Z t a (ds.map Step2.pivot) (graph s Z a t (ds.map Step2.pivot))

theorem ModelsAtHits.required {graph : Graphs F n r} (m : ModelsAtHits A graph) :
    Required A (install graph) := by
  intro s Z T a t ds x y lo hi h good rd hit
  exact (m lo hi h good rd hit).within
    (scheduleLog_contacts h good (Nat.le_add_right (2*n) r) hit)

end UMP.HI.Face.Stair.Logged.Compact
