import UMP.UnitColumnPack
import UMP.UnitScatter

/-! # Identifying the stream of writes in each kind of packet -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)


open Bands UnitWall

/-- An explicit upper bound on the number of stores, including
repeated destinations. The row domain is common to all the columns. -/
def Generated (col : Fin v → UnitColumn F) (h e : ℕ) : Prop :=
  ∃ xs : List (Store v F), col = Store.pack xs ∧ xs.length ≤ e ∧ ∀ x ∈ xs, x.row < h

omit [Field F] [DecidableEq F] in
theorem empty_data (h e : ℕ) : Generated (F := F) (v := v) (fun _ => ∅) h e := by
  refine ⟨[],?_,Nat.zero_le _,by simp⟩
  funext i
  rw [Store.pack_eq]
  rfl

omit [DecidableEq F] in
theorem initial_data (h e : ℕ) (v : ℕ) :
    Generated (fun i : Fin v => if i.val = 0 then (∅ : UnitColumn F).insert 0 1 else ∅)
      (h+1) (e+1) := by
  by_cases hv : 0 < v
  · refine ⟨[⟨⟨0,hv⟩,0,1⟩],?_,by simp,?_⟩
    · funext i
      rw [Store.pack_eq]
      by_cases f : i.val = 0
      · simp only [f,ite_true,List.filter_cons,beq_self_eq_true,List.filter_nil]; rfl
      simp [f,Ne.symm f]; rfl
    intro x m
    obtain rfl := List.mem_singleton.mp m
    exact Nat.zero_lt_succ _
  refine ⟨[],?_,Nat.zero_le _,by simp⟩
  exact funext fun i => (hv (Nat.zero_lt_of_lt i.isLt)).elim

theorem scattered {X K : Type} [DecidableEq K] {m : ℕ} (src : Fin m → K) (dst : Fin v → K)
    (val : Fin m → Fin v → F) (addr : X → K × K) (es : List X) (lim : m ≤ h) :
    Generated (UnitWall.scatter src dst val addr es) h (es.length+1) := by
  refine ⟨scatterWrites src dst val addr es,rfl,
    (List.length_filterMap_le _ _).trans (Nat.le_succ _),?_⟩
  intro x mx
  obtain ⟨z,_,e⟩ := List.mem_filterMap.mp mx
  obtain ⟨i,_,m⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp m
  exact i.isLt.trans_le lim

end UMP.UnitCost.Columns
