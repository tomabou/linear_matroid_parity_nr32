import UMP.ShellLinkCut
import Mathlib.Data.Nat.Log

/-! # Counted all-level forest for arbitrary edits to the cover

The potential of an active edge is the number of higher levels
it has yet to reach. Only zero crossings modify the forests.
-/

namespace UMP.Connect.Tower
variable {V : Type} [DecidableEq V] [Fintype V] {N i : ℕ} {e a : Edge V}
    {L H M : State V} {t : List (State V)} {o : Option (Edge V)}

theorem Good.weight_le (h : Good N i L t) : weight t ≤ t.length * L.edges.length := by
  induction h with
  | top => simp [weight]
  | @step i L H t _ sub hi ih =>
    have le := hi.row.simple.length_le_of_subset sub.edges
    rw [weight_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ L.edges.length]
    exact Nat.add_le_add le (ih.trans (Nat.mul_le_mul_left _ le))

theorem init_good (d i N : ℕ) (lo : 2^(i+d) ≤ N) (hi : N < 2^(i+d+1)) :
    Good N i (empty V) (List.replicate d (empty V)) := by
  induction d generalizing i with
  | zero =>
    refine .top ⟨empty_valid,?_,.nil⟩ hi
    intro x
    have e : part (empty V).tree x = {x} := by
      ext y
      simp [part,empty,label,eq_comm]
    rw [e,Finset.card_singleton,Nat.mul_one]
    exact lo
  | succ d ih =>
    rw [show i+d.succ = i+1+d by omega] at lo hi
    have h := ih (i+1) lo hi
    rw [List.replicate_succ]
    refine .step ⟨empty_valid,?_,.nil⟩ ⟨List.Subset.refl _,List.Subset.refl _⟩ h
    intro x
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_succ i))).trans (h.row.size x)

def cap (V : Type) [Fintype V] := max 1 (Fintype.card V)
def depth (V : Type) [Fintype V] := Nat.log 2 (cap V)

theorem Good.grow (h : Good (cap V) 0 L t) (fresh : e ∉ L.edges) :
    Good (cap V) 0 (add L e) t := by
  apply h.enlarge
  · refine ⟨h.row.valid.add _,?_,(add_edges _ _).nodup_iff.mpr
      (List.nodup_cons.mpr ⟨fresh,h.row.simple⟩)⟩
    intro x
    rw [pow_zero,one_mul]
    exact (Finset.card_le_univ _).trans (le_max_right _ _)
  · unfold add
    dsimp only
    split
    · exact ⟨List.Subset.refl _,List.subset_cons_of_subset _ (List.Subset.refl _)⟩
    · exact ⟨List.subset_cons_of_subset _ (List.Subset.refl _),List.Subset.refl _⟩

structure Book (V : Type) where
  index : Index V
  levels : List (State V)
  cost : ℕ

def start (V : Type) [Fintype V] : Book V :=
  ⟨zero V,List.replicate (depth V) (empty V),0⟩

structure Account (b : Book V) (m : ℕ) : Prop where
  correct : Correct b.index
  good : Good (cap V) 0 b.index.view b.levels
  len : b.levels.length = depth V
  paid : b.cost + 2*depth V*b.index.view.edges.length ≤ 2*weight b.levels + 3*depth V*m

variable {b : Book V} {m k : ℕ}

theorem start_ok : Account (start V) 0 := by
  have pos : cap V ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)).ne'
  refine ⟨zero_correct,init_good _ 0 _ ?_ ?_,List.length_replicate,?_⟩
  · rw [Nat.zero_add]
    exact Nat.pow_log_le_self _ pos
  · rw [Nat.zero_add]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  · simp [start,zero,State.edges,empty]

theorem Account.total (h : Account b m) : b.cost ≤ 3*depth V*m := by
  have upper := h.good.weight_le
  rw [h.len] at upper
  have paid := h.paid
  rw [Nat.mul_assoc 2] at paid
  omega

theorem Account.more (h : Account b m) (le : m ≤ k) : Account b k :=
  ⟨h.correct,h.good,h.len,h.paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)⟩

def Book.set (b : Book V) (e : Edge V) (n : ℕ) : Book V :=
  let s := b.index
  let d := put e n s.dict
  if s.count e = 0 then
    if n = 0 then ⟨⟨d,s.view⟩,b.levels,b.cost⟩
    else ⟨⟨d,add s.view e⟩,b.levels,b.cost⟩
  else
    if n = 0 then
      let z := remove s.view b.levels e
      ⟨⟨d,z.low⟩,z.tail,b.cost+z.cost⟩
    else ⟨⟨d,s.view⟩,b.levels,b.cost⟩

theorem Book.set_count (b : Book V) (e a : Edge V) (n : ℕ) :
    (b.set e n).index.count a = if a = e then n else b.index.count a := by
  simp only [Book.set,Index.count]
  split_ifs <;> simp_all only [get_put,ite_true,ite_false]

theorem Account.set (h : Account b m) (e : Edge V) (n : ℕ) :
    Account (b.set e n) (m+1) := by
  have ref := h.correct.set e n
  have keys := keys_put e n h.correct.keys
  have paid := h.paid
  simp only [Book.set,Index.set] at ref ⊢
  split_ifs at ref ⊢
  · exact ⟨ref,h.good,h.len,(h.more (Nat.le_succ _)).paid⟩
  · next hz _ =>
    have fresh := mt (h.correct.present e).mp (show ¬ 0 < b.index.count e by omega)
    refine ⟨ref,h.good.grow fresh,h.len,?_⟩
    dsimp only
    rw [(add_edges _ _).length_eq,List.length_cons,Nat.mul_succ,Nat.mul_succ]
    omega
  · obtain ⟨g,len,perm,fee⟩ := remove_spec h.good e
    have size := perm.length_eq.trans_le List.length_erase_le
    have charge := Nat.mul_le_mul_left (2*depth V) size
    rw [h.len] at len fee
    refine ⟨⟨keys,g.row.valid,?_⟩,g,len,?_⟩
    · intro v
      dsimp only
      rw [perm.count_eq,← (drop_edges b.index.view e).count_eq]
      exact ref.represents v
    · dsimp only
      rw [Nat.mul_succ]
      omega
  · exact ⟨ref,h.good,h.len,(h.more (Nat.le_succ _)).paid⟩

end UMP.Connect.Tower
