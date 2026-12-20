import UMP.UnitSplitMask

/-!
# Connecting the position arrays to a mathematical compression

The representatives for the correctness proof are read at exactly
the positions delivered by the scalar compaction loop.
-/
namespace UMP.UnitCost.Split
open Dedup Positions
variable {F : Type} {n r : ℕ} {A : PairMatrix F r n} {b : Array Bool} {s : Positions.State}

theorem label_mem (i : ℕ) :
    i ∈ labels b n ↔ i < n ∧ b[i]?.getD false = true := by
  simp [labels]

theorem in_order (i : Fin n) (yes : b[i.val]?.getD false = true) :
    (labels b n)[(labels b i.val).length]? = some i.val := by
  have eq : ∃ l, labels b n = labels b i.val ++ i.val :: l := by
    have n' : n = (i.val+1) + (n - (i.val+1)) := by omega
    rw [congrArg (labels b) n']
    simp only [labels,List.range_add (n := i.val+1),List.range_succ (n := i.val),
      List.filter_append,List.filter_cons,yes,ite_true,List.append_assoc,
      List.singleton_append]
    exact ⟨_,rfl⟩
  obtain ⟨l,e⟩ := eq
  rw [e,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

variable (v : Valid b n s)

def position (j : Fin s.1) : Fin (labels b n).length := j.cast v.count

def atPosition (j : Fin s.1) : Fin n :=
  ⟨(labels b n).get (position v j),
    ((label_mem _).mp (List.get_mem _ (position v j))).1⟩

theorem markedAt (j : Fin s.1) : b[(atPosition v j).val]?.getD false = true :=
  ((label_mem _).mp (List.get_mem _ (position v j))).2

theorem direct (j : Fin s.1) : s.2.1[j.val]? = some (atPosition v j).val := by
  rw [v.order _ j.isLt,List.getElem?_eq_getElem (j.isLt.trans_eq v.count)]
  rfl

theorem positioned (j : Fin s.1) :
    (labels b n)[j.val]? = some (atPosition v j).val :=
  (v.order _ j.isLt).symm.trans (direct v j)

theorem labels_unique : (labels b n).Nodup := List.nodup_range.filter _

theorem at_injective : Function.Injective (atPosition v) := by
  intro i j h
  exact Fin.ext (congrArg (@Fin.val (labels b n).length) (List.nodup_iff_injective_get.mp labels_unique
    (show (labels b n).get (position v i) = (labels b n).get (position v j) from
      congrArg Fin.val h)))

theorem found (i : Fin n) (h : b[i.val]?.getD false = true) :
    ∃ j : Fin s.1, atPosition v j = i ∧ j.val = (labels b i.val).length := by
  have read := in_order i h
  have lt : (labels b i.val).length < (labels b n).length :=
    List.getElem?_eq_some_iff.mp read |>.choose
  let j : Fin s.1 := ⟨_,lt.trans_eq v.count.symm⟩
  exact ⟨j,Fin.ext (Option.some.inj ((positioned v j).symm.trans read)),rfl⟩

def compressed (h : Marks A b) : Compression A s.1 where
  rep := atPosition v
  cover x := by
    obtain ⟨y,e,w⟩ := h.covers x
    obtain ⟨j,t,_⟩ := found v y e
    exact ⟨j,by rw [t,w]⟩
  unique := fun i j e => at_injective v (h.unique _ _ (markedAt v i) (markedAt v j) e)

end UMP.UnitCost.Split
