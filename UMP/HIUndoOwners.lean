import UMP.HIUndoDestination
import UMP.HIWallSchedule

/-!
# One array pass for all reverse destinations

The wall schedule visits strict containers first. At each visit overwrite
the owner of each member with the current cut. The final write at a tip
therefore names its smallest containing cut. The counter measures these
array writes separately from allocation and the cost of ordering.
-/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Frozen Augment Peel Reverse Static

variable {F : Type} [Field F] {n r N j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {e : Node n r N × Node n r N}

namespace OwnerSweep

abbrev Bank (n r N : ℕ) := Array (Wall n r N) × ℕ

def start (n r N : ℕ) : Bank n r N :=
  (Array.replicate (2*n+r+2*(N+1)) ∅,0)

def get (p : Bank n r N) (x : Node n r N) : Wall n r N :=
  p.1[wallID x]?.getD ∅

def put (H : Wall n r N) (p : Bank n r N) (x : Node n r N) : Bank n r N :=
  (p.1.setIfInBounds (wallID x) H,p.2+1)

def visit (p : Bank n r N) (H : Wall n r N) : Bank n r N :=
  (Peel.ordered wallID wallID_inj H).foldl (put H) p

def sweep (L : List (Wall n r N)) := L.foldl visit (start n r N)

theorem writes (H : Wall n r N) (p : Bank n r N) (xs : List (Node n r N)) :
    (xs.foldl (put H) p).1.size = p.1.size ∧
    (xs.foldl (put H) p).2 = p.2 + xs.length := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    obtain ⟨size,w⟩ := ih (put H p x)
    rw [size,w,List.length_cons]
    simp [put,Nat.add_assoc,Nat.add_comm]

theorem sweep_size (L : List (Wall n r N)) :
    (sweep L).1.size = 2*n+r+2*(N+1) ∧ (sweep L).2 = (L.map Finset.card).sum := by
  induction L using List.reverseRecOn with
  | nil => simp [sweep,start]
  | append_singleton L H ih =>
    have eq : sweep (L ++ [H]) = visit (sweep L) H := by simp [sweep]
    rw [eq,visit]
    obtain ⟨size,w⟩ := writes H (sweep L) (Peel.ordered wallID wallID_inj H)
    rw [size,w,Peel.ordered_size,ih.1,ih.2]
    simp

end OwnerSweep

def undoOwners (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) : (Node n r N → Finset (Node n r N)) × ℕ :=
  let p := OwnerSweep.sweep (scheduleWalls (cuts s Z t j))
  (OwnerSweep.get p,p.2)

omit [Field F] in
theorem undoOwners_count (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) :
    (undoOwners s Z t j).2 = ∑ H ∈ cuts s Z t j, H.card := by
  obtain ⟨eq,nd,_⟩ := schedule_spec (cuts s Z t j)
  exact (OwnerSweep.sweep_size _).2.trans (by rw [← List.sum_toFinset _ nd,eq])

namespace OwnerSweep

theorem read_writes (H : Wall n r N) (p : Bank n r N) (xs : List (Node n r N))
    (x : Node n r N) (size : p.1.size = 2*n+r+2*(N+1)) :
    get (xs.foldl (put H) p) x = if x ∈ xs.toFinset then H else get p x := by
  induction xs generalizing p with
  | nil => simp
  | cons y xs ih =>
    rw [List.foldl_cons,ih (put H p y) (by simp [put,size])]
    by_cases mem : x ∈ xs
    · simp [mem]
    by_cases eq : x = y
    · subst y
      have room := wallID_lt x
      simp [mem,get,put,size,room]
    · have ne : wallID y ≠ wallID x := fun e => eq (wallID_inj e).symm
      simp [mem,eq,get,put,ne]

theorem read_last (L : List (Wall n r N)) (H : Wall n r N) (x : Node n r N) :
    get (sweep (L ++ [H])) x = if x ∈ H then H else get (sweep L) x := by
  have eq : sweep (L ++ [H]) = visit (sweep L) H := by simp [sweep]
  rw [eq,visit,read_writes _ _ _ _ (sweep_size L).1,
    Peel.ordered_set]

theorem read_least {L : List (Wall n r N)} {C : Wall n r N} {x : Node n r N}
    (order : L.Pairwise (fun U V => ¬ U ⊂ V)) (m : C ∈ L) (inside : x ∈ C)
    (least : ∀ H ∈ L, x ∈ H → C ⊆ H) : get (sweep L) x = C := by
  induction L using List.reverseRecOn with
  | nil => simp at m
  | append_singleton L H ih =>
    rw [read_last]
    obtain ⟨ordered,_,earlier⟩ := List.pairwise_append.mp order
    rcases List.mem_append.mp m with prior|last
    · by_cases hx : x ∈ H
      · have mem : H ∈ L ++ [H] := List.mem_append_right _ List.mem_cons_self
        rw [ite_eq_left hx]
        exact (eq_of_subset_of_not_ssubset (least H mem hx)
          (earlier C prior H List.mem_cons_self)).symm
      · rw [ite_eq_right hx]
        exact ih ordered prior (fun _ m => least _ (List.mem_append_left _ m))
    · rw [List.mem_singleton.mp last] at inside ⊢
      exact ite_eq_left inside

end OwnerSweep

theorem Contacts.owner_eq (a : Contacts h t j ps) (m : e ∈ keptPairs s Z t j) :
    (undoOwners s Z t j).1 e.1 = undoCut s Z t j e.1 := by
  obtain ⟨eq,_,pw⟩ := schedule_spec (cuts s Z t j)
  obtain ⟨cut,inside,_,least⟩ := a.undoCut_spec m
  apply OwnerSweep.read_least pw _ inside
  · exact fun _ mem => least _ (eq ▸ List.mem_toFinset.mpr mem)
  · exact List.mem_toFinset.mp (eq.symm ▸ cut)

end UMP.HI.PhaseLink.Reduced
