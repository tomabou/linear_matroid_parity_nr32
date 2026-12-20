import UMP.WallStreamOwners
import UMP.WallWidthTable
import UMP.WallRecordTable

/-! # Streaming physical positions from the cached child rows

A descriptor points into the actual record table. The first entrance is
shared by all choices at length one. Its value may vanish by inheritance.
No contact is generated for the placeholder exit of a gap.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell.Border
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {prev : Cache n r N F}
    {x y : Node n r N} {u : Owner n r N} {b : Bool}

abbrev Address (n r N : ℕ) :=
  (Fin n × Bool) ⊕ (Wall n r N × Option (ℕ × UMP.Selection n))

def group : Address n r N → Owner n r N
  | .inl (i,_) => .inl i
  | .inr (K,_) => .inr K

section
variable (s Z t j H prev)

def splitAt (K : Wall n r N) :=
  (lookupTip s Z t j K,Records.wallBud s Z t j K)

def positions : Owner n r N → Block (Address n r N)
  | .inl i, b => if decide (i ∈ s) = b then [.inl (i,false),.inl (i,true)] else []
  | .inr K, b => (contactList s Z K (prev K) (splitAt s Z t j K) b).map fun a => .inr (K,a)

def read : Address n r N → Records.Port n r N F
  | .inl (i,d) => Records.atom s Z t j i d
  | .inr (K,none) => Records.entrance s Z t j H K 1
  | .inr (K,some (k,R)) => (Records.materialize s Z t j H K (prev K) (k,some R)).exit

def cells := emit (positions s Z t j prev) (owners s Z t j H)

end

omit [Field F] in
theorem owned {a : Address n r N} (ma : a ∈ positions s Z t j prev u b) :
    group a = u := by
  cases u with
  | inl i =>
    rw [positions] at ma
    split at ma
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ma
      rcases ma with rfl|rfl <;> rfl
    · contradiction
  | inr K =>
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp ma
    rfl

omit [Field F] in
theorem mem_cells {a d : Address n r N} :
    (a,d) ∈ cells s Z t j H prev ↔
      group a ∈ owners s Z t j H ∧ group d ∈ owners s Z t j H ∧ group a ≠ group d ∧
      a ∈ positions s Z t j prev (group a) true ∧ d ∈ positions s Z t j prev (group d) false := by
  rw [cells,mem_emit owners_nd]
  constructor
  · rintro ⟨u,m,v,l,ne,i,k⟩
    rw [owned i,owned k]
    exact ⟨m,l,ne,i,k⟩
  · rintro ⟨m,l,ne,i,k⟩
    exact ⟨_,m,_,l,ne,i,k⟩

section
variable [DecidableEq F] {k : ℕ} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))}

theorem positions_fit (c : Contacts h t j ps)
    (good : Stored.unpack T = fundamental h) (bound : 2*n ≤ N)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j ps H prev)
    (m : u ∈ owners s Z t j H) : Fits s (foot u) (positions s Z t j prev u) := by
  cases u with
  | inl i =>
    by_cases e : i ∈ s
    · have eq : ({i} : UMP.Selection n) ∩ s = {i} :=
        inter_eq_left.mpr (singleton_subset_iff.mpr e)
      simp [Fits,foot,positions,e,eq]
    · have eq : ({i} : UMP.Selection n) \ s = {i} := by ext; simp; grind
      simp [Fits,foot,positions,e,eq]
  | inr K =>
    have ch := (c.src.wallKids_child cut).mp (child.mp m)
    have sp := Records.split_read c ch.1
    have lim (b) : (positions s Z t j prev (.inr K) b).length ≤
        5 * (localSupport (sideSet s b) K).card := by
      rw [positions,List.length_map,contactList_length]
      exact (valid K ch).contactWidth_le c good bound hit ch.1 sp.1 sp.2.1 sp.2.2 b
    have e : localSupport (sideSet s true) K = foot (.inr K) ∩ s := by
      ext; simp [foot,sideSet,localSupport,and_comm]
    have f : localSupport (sideSet s false) K = foot (.inr K) \ s := by
      ext; simp [foot,sideSet,localSupport,and_comm]
    exact ⟨e ▸ lim true,f ▸ lim false⟩

theorem cells_le (c : Contacts h t j ps)
    (good : Stored.unpack T = fundamental h) (bound : 2*n ≤ N)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j ps H prev) :
    (cells s Z t j H prev).length ≤ 25 * (wallCells s Z t j H).card :=
  emit_bound (fun _ m => positions_fit c good bound hit cut valid m) (order_separated c.src cut)

/-- A different cache is permitted on entry to each parent. Only the rows
of that parent's immediate children need to be correct. -/
theorem phase_area (c : Contacts h t j ps)
    (good : Stored.unpack T = fundamental h) (bound : 2*n ≤ N)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (caches : Wall n r N → Cache n r N F)
    (valid : ∀ J ∈ cuts s Z t j, ChildrenOK s Z t j ps J (caches J)) :
    let B := ∑ J ∈ cuts s Z t j, (cells s Z t j J (caches J)).length
    B ≤ 25 * (s.card * (n-s.card)) ∧ 2*B ≤ 25 * (n*r) := by
  intro B
  have lim : B ≤ 25 * (s.card * (n-s.card)) := by
    refine le_trans ?_ (Nat.mul_le_mul_left 25 (wallCells_bound s Z t j))
    rw [Finset.mul_sum]
    exact sum_le_sum fun J m => cells_le c good bound hit m (valid J m)
  refine ⟨lim,(Nat.mul_le_mul_left 2 lim).trans ?_⟩
  rw [Nat.mul_left_comm,← Nat.mul_assoc 2 s.card,Nat.mul_comm n r]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h.independent.bound (Nat.sub_le _ _))

end
end UMP.HI.PhaseLink.Reduced.Static.Stream
