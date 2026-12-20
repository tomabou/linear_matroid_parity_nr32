import UMP.WallAnchorStream
import UMP.WallWidthWires
import UMP.WallSkipVolume

/-! # A single compact traversal with the physical cross-unit stream

The local solver receives the list of cells once, before its length loop.
Only counts of slots, records and contact descriptors are charged here.
Computing the scalar at a descriptor is a separate obligation.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream
open Dictionary Config Cover Finset Augment Peel Reverse
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Wall n r N} {prev : Cache n r N F}

/-- Data passed by the postorder loop to a local solver. -/
structure Frame (n r N : ℕ) (F : Type) where
  records : List (Records.Pair n r N F)
  start : Records.Port n r N F
  spokes : List (Address n r N)
  links : List (Option (Records.Pair n r N F) × Records.Port n r N F)
  pairs : List (Address n r N × Address n r N)
  port : Address n r N → Records.Port n r N F

abbrev Solver (n r N : ℕ) (F : Type) :=
  Wall n r N → Cache n r N F → Frame n r N F → ℕ → Entry n r N F

section
variable (s Z t j) (solve : Solver n r N F)

def frame (H : Wall n r N) (prev : Cache n r N F) : Frame n r N F :=
  ⟨Records.table s Z t j H prev,Records.anchor s Z t j H,spokes s Z t j H prev,
    Records.links s Z t j H prev,cells s Z t j H prev,read s Z t j H prev⟩

def invoke : Step n r N F := fun H cache => solve H cache (frame s Z t j H cache)

structure Out (n r N : ℕ) (F : Type) where
  cache : Cache n r N F
  slots : ℕ
  rows : ℕ
  anchors : ℕ
  wires : ℕ
  contacts : ℕ

def run : List (Wall n r N) → Out n r N F
  | [] => ⟨fun _ _ => blank,0,0,0,0,0⟩
  | J :: l =>
    let a := run l
    let block := frame s Z t j J a.cache
    let single := solve J a.cache block
    let values := (List.range (limit s Z t j J)).map fun i => single (i+1)
    ⟨fun C => if C = J then fun k => values[k-1]?.getD blank else a.cache C,
      a.slots + values.length,a.rows + block.records.length,a.anchors + block.spokes.length,
      a.wires + block.links.length,a.contacts + block.pairs.length⟩

theorem wires_le (l : List (Wall n r N)) :
    (run s Z t j solve l).wires ≤ (run s Z t j solve l).rows := by
  induction l with
  | nil => exact le_rfl
  | cons J l ih =>
    rw [run]
    exact Nat.add_le_add ih (Records.links_length s Z t j J _)

theorem erase (l : List (Wall n r N)) :
    ((run s Z t j solve l).cache,(run s Z t j solve l).slots) =
      compact s Z t j (invoke s Z t j solve) l := by
  induction l with
  | nil => rfl
  | cons J l ih =>
    rw [run,compact,← ih]
    rfl

theorem cache_eq (l : List (Wall n r N)) :
    (run s Z t j solve l).cache =
      (build (clamped s Z t j (invoke s Z t j solve)) l).1 := by
  rw [← compact_eq]
  exact congrArg Prod.fst (erase s Z t j solve l)

end
variable {solve : Solver n r N F} [DecidableEq F] {k : ℕ}
    {T : Stored.Packed F s Z} {x y : Node n r N} {ds : List (Step2 (Node n r N))}

theorem count (c : Contacts h t j ps)
    (good : Stored.unpack T = fundamental h) (bound : 2*n ≤ N)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (ok : WithinLimit s Z t j ps (invoke s Z t j solve))
    {l : List (Wall n r N)} (nd : l.Nodup)
    (order : l.Pairwise (fun U V => ¬ U ⊂ V))
    (closed : ∀ J ∈ l, J ∈ cuts s Z t j ∧ ∀ C ∈ cuts s Z t j, C ⊂ J → C ∈ l) :
    (run s Z t j solve l).rows ≤ 5 * ∑ J ∈ l.toFinset, capacity J ∧
    (run s Z t j solve l).anchors ≤ 5 * ∑ J ∈ l.toFinset, capacity J ∧
    (run s Z t j solve l).contacts ≤ 25 * ∑ J ∈ l.toFinset, (wallCells s Z t j J).card := by
  induction l with
  | nil => simp [run]
  | cons J l ih =>
    obtain ⟨ne,dist⟩ := List.nodup_cons.mp nd
    obtain ⟨first,pw⟩ := List.pairwise_cons.mp order
    obtain ⟨cut,under⟩ := closed J List.mem_cons_self
    have tail : ∀ K ∈ l, K ∈ cuts s Z t j ∧ ∀ C ∈ cuts s Z t j, C ⊂ K → C ∈ l := by
      intro K mk
      obtain ⟨m,w⟩ := closed K (.tail _ mk)
      refine ⟨m,fun C mc sub => ?_⟩
      exact (List.mem_cons.mp (w C mc sub)).resolve_left
        (fun eq => first K mk (eq ▸ sub))
    have valid : ChildrenOK s Z t j ps J (run s Z t j solve l).cache := by
      rw [cache_eq]
      intro C ch
      exact (ok.correct c good bound hit).induct pw tail C
        ((List.mem_cons.mp (under _ ch.1 ch.2.1)).resolve_left
          (Finset.ssubset_iff_subset_ne.mp ch.2.1).2)
    have recs := valid.table_length_le c good bound hit cut
    have cost := cells_le c good bound hit cut valid
    have links := spokes_le c good bound hit cut valid
    obtain ⟨a,b,d⟩ := ih dist pw tail
    simp only [run,frame,List.toFinset_cons,sum_insert (show J ∉ l.toFinset by simpa)]
    omega

/-- The very same execution yields the typed root cache and the physical list counts.
No condition is imposed on the solver at skipped lengths. -/
theorem certified (c : Contacts h t j ps)
    (good : Stored.unpack T = fundamental h) (bound : 2*n ≤ N)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (ok : WithinLimit s Z t j ps (invoke s Z t j solve)) :
    let a := run s Z t j solve (scheduleWalls (cuts s Z t j))
    let root : WallOutput s Z t j := fun H => a.cache H.val
    root.Local ps ∧ StorageBound s Z t j a.cache ∧
    a.slots ≤ min (n*j) (r*j + 2*(2*n+r+2*(N+1))) ∧
    a.wires ≤ a.rows ∧ a.rows ≤ 5*(n*j) ∧ a.anchors ≤ 5*(n*j) ∧
    2*a.contacts ≤ 25*(n*r) := by
  obtain ⟨eq,nd,ord⟩ := schedule_spec (cuts s Z t j)
  have mem (J) : J ∈ scheduleWalls (cuts s Z t j) ↔ J ∈ cuts s Z t j := by
    rw [← List.mem_toFinset,eq]
  obtain ⟨rows,anchors,contacts⟩ := count c good bound hit ok nd ord
    (fun J m => ⟨(mem J).mp m,fun C w _ => (mem C).mpr w⟩)
  rw [eq] at rows anchors contacts
  have law := ok.correct c good bound hit
  dsimp only
  have total := Nat.mul_le_mul_left 5 (logged_total_volume h good bound hit)
  refine ⟨?_,?_,?_,wires_le _ _ _ _ _ _,rows.trans total,anchors.trans total,?_⟩
  · rw [cache_eq]
    exact law.local_output
  · rw [cache_eq]
    exact law.storage c good bound hit
  · have e := congrArg Prod.snd (erase s Z t j solve (scheduleWalls (cuts s Z t j)))
    exact le_trans e.le (compactOutput_bound h good bound hit _)
  · refine (Nat.mul_le_mul_left 2 (contacts.trans
      (Nat.mul_le_mul_left _ (wallCells_bound s Z t j)))).trans ?_
    rw [Nat.mul_left_comm,← Nat.mul_assoc 2 s.card,Nat.mul_comm n r]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h.independent.bound (Nat.sub_le _ _))

end UMP.HI.PhaseLink.Reduced.Static.Stream
