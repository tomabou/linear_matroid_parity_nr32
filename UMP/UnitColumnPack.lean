import UMP.UnitColumnBatch
import UMP.WallBandsColumns

/-! # A single scatter and one materialization per column -/
namespace UMP.UnitCost.Columns
open Sparse UnitSearch HI.PhaseLink.Reduced.Static.Stream
variable {F : Type} [Field F] [DecidableEq F] {r n v h : ℕ} (A : PairMatrix F r n)


open Bands Finset

def collect {α : Type} (f : Fin v → α × ℕ) :=
  let a := Vector.ofFn f
  (a.map Prod.fst,8+20*v+(a.toArray.toList.map Prod.snd).sum)

theorem at_col {α : Type} (f : Fin v → α × ℕ) (i : Fin v) :
    (collect f).1[i.val] = (f i).1 := by simp [collect]

theorem expense {α : Type} (f : Fin v → α × ℕ) :
    (collect f).2 = 8+20*v+∑ i, (f i).2 := by
  simp only [collect,Vector.toArray_ofFn,Array.toList_ofFn,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply]

def entries (xs : List (Store v F)) (j : ℕ) :=
  ((Buckets.build (fun x => x.col.val) v xs)[j]?.getD []).map Store.entry

/-- The buckets are shared. A buffer can have arbitrary old contents. -/
def pack (h : ℕ) (b : Vector (Space F) v) (xs : List (Store v F)) :=
  let a := Buckets.build (fun x => x.col.val) v xs
  let q := collect fun i : Fin v =>
    build A h b[i.val] ((a[i.val]?.getD []).map Store.entry)
  (q.1,q.2+20+12*v+40*xs.length)

variable {xs : List (Store v F)} {b : Vector (Space F) v}

structure Room (h : ℕ) (b : Vector (Space F) v) (xs : List (Store v F)) : Prop where
  base : ∀ i : Fin v, h ≤ b[i.val].1.size
  log : ∀ i : Fin v, (entries xs i.val).length ≤ b[i.val].2.size

structure Ready (h : ℕ) (col : Fin v → UnitColumn F) (a : Vector (Column F) v) : Prop where
  atIdx : ∀ i : Fin v, Holds h (col i) a[i.val]

omit [Field F] [DecidableEq F] in
theorem entries_le (xs : List (Store v F)) :
    (∑ i : Fin v, (entries xs i.val).length) ≤ xs.length := by
  have d := Buckets.total (fun x : Store v F => x.col.val) v xs
  rw [← Fin.sum_univ_eq_sum_range] at d
  simpa only [entries,List.length_map] using d

theorem packed (ok : Room h b xs) (lim : ∀ x ∈ xs, x.row < h) :
    Ready h (Store.pack xs) (pack A h b xs).1 ∧
      (pack A h b xs).2 ≤ 100*(1+v+xs.length) := by
  let f := fun i : Fin v => build A h b[i.val] (entries xs i.val)
  have spec (i : Fin v) : Holds h (Store.pack xs i) (f i).1 ∧
      (f i).2 ≤ 12+48*(entries xs i.val).length := by
    have eq : Store.pack xs i = UnitColumn.ofList (entries xs i.val) := by
      rw [Store.pack_eq,entries,Buckets.lookup _ _ _ i.isLt]; rfl
    rw [eq]
    apply build_eq A _ (ok.base i) _ (ok.log i)
    intro p m
    rw [entries,Buckets.lookup _ _ _ i.isLt] at m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    exact lim x (List.mem_filter.mp mx).1
  constructor
  · refine ⟨fun i => ?_⟩
    change Holds h _ (collect f).1[i.val]
    rw [at_col]
    exact (spec i).1
  change (collect f).2+20+12*v+40*xs.length ≤ _
  have bd := sum_le_sum (s := univ) fun i _ => (spec i).2
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at bd
  rw [expense]
  have tot := entries_le xs
  omega

end UMP.UnitCost.Columns
