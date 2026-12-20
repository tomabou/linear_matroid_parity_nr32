import UMP.HIUndoBuckets
import UMP.HIUndoCuts
import UMP.HIUndoDestination
import UMP.HIMergeRankTail

/-! # Transpose the actual retained-pivot stream

No ordering of all physical labels is required. Destinations receive
each source at most once in the order of the recorded surviving pivots.
The length of every bucket agrees with the sorted specification and the
sum of these lengths is exactly the number of prepends. -/

namespace UMP.HI.Reverse.Heads
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]

theorem buckets_total {dest : V × V → List V} {L : List (V × V)}
    (nd : ∀ e ∈ L, (dest e).Nodup) :
    (buckets dest L).2 = ∑ v, ((buckets dest L).1 v).length := by
  rw [buckets_work]
  simp only [buckets_eq nd,List.length_map]
  induction L with
  | nil => simp
  | cons e L ih =>
    have tail := ih (fun q m => nd q (List.mem_cons_of_mem _ m))
    have step (v : V) :
        ((e::L).filter fun q => decide (v ∈ dest q)).length =
        (if v ∈ dest e then 1 else 0) + (L.filter fun q => decide (v ∈ dest q)).length := by
      by_cases m : v ∈ dest e <;> simp [m,Nat.add_comm]
    simp only [step,List.map_cons,List.sum_cons,tail,sum_add_distrib]
    rw [← sum_filter]
    have eq : univ.filter (fun v => v ∈ dest e) = (dest e).toFinset := by ext; simp
    rw [eq,sum_const,nsmul_eq_mul,mul_one,List.toFinset_card_of_nodup (nd e List.mem_cons_self)]
    rfl

end UMP.HI.Reverse.Heads

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse

set_option synthInstance.maxSize 2048

variable {F : Type} [Field F] {n r N j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {e : Node n r N × Node n r N} {v x : Node n r N}

def undoSources (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) :=
  (survivors (setup s Z N) t j ps).map Model.Frame.Named

theorem Contacts.source_mem (a : Contacts h t j ps) :
    e ∈ undoSources s Z t j ps ↔ e ∈ keptPairs s Z t j := by
  rw [← a.src.kept,pairs,List.mem_toFinset]
  rfl

theorem Contacts.sources_apart (a : Contacts h t j ps) :
    (undoSources s Z t j ps).Pairwise fun p q => p.1 ≠ q.1 := by
  have apart := (a.src.log.chain.separate.kept ((setup s Z N).dropPivot t j)).apart
  have name (p : Pivot (Node n r N)) : (Model.Frame.Named p).1 = endpoint p false := by
    cases b : p.tipRow <;> simp [Model.Frame.Named,endpoint,b]
  rw [undoSources,List.pairwise_map]
  exact apart.imp fun {p q} no => by
    rw [name,name]; exact no false false

theorem Contacts.tips_total (a : Contacts h t j ps)
    (bound : N = 2*n+r) (dim : r ≤ 2*n) (lo : 2 ≤ j) (hi : j < longLayer r) :
    (∑ v : Node n r N, (undoTips s Z t j v).length) ≤ 128*(n*r) := by
  have cap : Fintype.card (Node n r N) ≤ 14*n := by
    have dimV : Fintype.card (Node n r N) ≤ 2*n+r+2*(N+1) := by
      simpa using Fintype.card_le_of_injective (fun u : Node n r N =>
        (⟨wallID u,wallID_lt u⟩ : Fin (2*n+r+2*(N+1)))) (fun _ _ e => wallID_inj (congrArg Fin.val e))
    have := Nat.sqrt_le_self (r-1)
    unfold longLayer at hi
    omega
  have depth : j + 1 ≤ r := by
    have := Nat.sqrt_le_self (r-1)
    unfold longLayer at hi
    omega
  refine (sum_le_sum (fun v _ => a.undo_sharp v)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (Nat.mul_le_mul cap depth).trans (by rw [Nat.mul_assoc]; gcongr; decide)


def undoIndex (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (ps : List (Pivot (Node n r N))) :=
  Heads.buckets (undoDest s Z t j) (undoSources s Z t j ps)

theorem Contacts.source_targets (a : Contacts h t j ps) :
    ∀ e ∈ undoSources s Z t j ps, (undoDest s Z t j e).Nodup :=
  fun _ m => a.dest_nodup (a.source_mem.mp m)

theorem Contacts.index_perm (a : Contacts h t j ps) (v : Node n r N) :
    ((undoIndex s Z t j ps).1 v).Perm (undoTips s Z t j v) := by
  rw [undoIndex,Heads.buckets_eq a.source_targets]
  refine (List.perm_ext_iff_of_nodup ?_ (undoTips_nodup s Z t j v)).mpr ?_
  · rw [List.Nodup,List.pairwise_map]
    exact a.sources_apart.filter _
  intro x
  constructor
  · intro m
    simp only [List.mem_map,List.mem_filter,decide_eq_true_eq] at m
    obtain ⟨q,⟨mq,inside⟩,rfl⟩ := m
    have kept := a.source_mem.mp mq
    exact mem_undoTips kept ((a.dest_mem kept v).mp inside)
  · unfold undoTips
    intro m
    obtain ⟨q,mq,rfl⟩ := mem_image.mp ((mem_sort _).mp m)
    obtain ⟨kept,test⟩ := mem_filter.mp mq
    simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
    exact ⟨q,⟨a.source_mem.mpr kept,(a.dest_mem kept v).mpr test⟩,rfl⟩

theorem Contacts.index_mem (a : Contacts h t j ps) (m : x ∈ undoTips s Z t j v) :
    x ∈ (undoIndex s Z t j ps).1 v :=
  (a.index_perm v).mem_iff.mpr m

theorem Contacts.index_length (a : Contacts h t j ps) (v : Node n r N) :
    ((undoIndex s Z t j ps).1 v).length ≤ j + 2 :=
  (a.index_perm v).length_eq.trans_le (a.undo_length v)

theorem Contacts.index_total (a : Contacts h t j ps) :
    (undoIndex s Z t j ps).2 = ∑ v : Node n r N, (undoTips s Z t j v).length := by
  rw [undoIndex,Heads.buckets_total a.source_targets]
  exact sum_congr rfl (fun v _ => (a.index_perm v).length_eq)

theorem Contacts.index_work (a : Contacts h t j ps)
    (bound : N = 2*n+r) (dim : r ≤ 2*n) (lo : 2 ≤ j) (hi : j < longLayer r) :
    (undoIndex s Z t j ps).2 ≤ 128*(n*r) :=
  a.index_total.trans_le (a.tips_total bound dim lo hi)

end UMP.HI.PhaseLink.Reduced
