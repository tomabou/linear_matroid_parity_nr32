import UMP.UnitTransfer

/-!
# Amortized cost of label creation and group changes

The credit depends only on the number of permanent labels and on
the sums of the binary logarithms of the physical block sizes. It is
a proof instrument. No logarithm is computed by the search.
-/
namespace UMP.UnitSearch
open HI HI.Config Finset

variable {V F : Type} [Fintype V] {s t : State V F} {c : Config V}
    {p q : Desk V} {x y : V} {k r a : ℕ}

def count (s : State V F) := (univ.filter fun x => s.labeled x = true).card

def tariff (r a : ℕ) := 10000*(r+a+1)

def credit (p : Desk V) (s : State V F) (r a : ℕ) :=
  tariff r a * count s + 16*p.dir.bank

/-- The optional numerical operation is consumed by the same
transition, before overwriting the old directory or clearing marks. -/
structure Act (V : Type) where
  desk : Desk V
  pivot : Option (Step2 V × V)
  price : ℕ

variable [DecidableEq V]

structure Correct (p : Desk V) (c : Config V) (s t : State V F)
    (k r a : ℕ) (d : Act V) : Prop where
  fit : Fits d.desk c t
  change : Change s t k
  pay : d.price + credit p s r a ≤ credit d.desk t r a

omit [DecidableEq V] in
theorem credit_le (a : ℕ) (cap : Fintype.card V ≤ 2^a) (ok : p.dir.Good) :
    credit p s r a ≤ (tariff r a + 16*a)*Fintype.card V := by
  have l : count s ≤ Fintype.card V := card_le_univ _
  have m := Nat.mul_le_mul_left (tariff r a) l
  have b := ok.bank_le cap
  unfold credit
  rw [Nat.add_mul,Nat.mul_assoc 16,mul_comm a]
  omega

theorem count_add (s t : State V F) (l : List V) (nd : l.Nodup)
    (has : ∀ z, s.labeled z = true → t.labeled z = true)
    (arr : ∀ z ∈ l, s.labeled z = false ∧ t.labeled z = true) :
    count s + l.length ≤ count t := by
  let old := univ.filter fun z => s.labeled z = true
  have dis : Disjoint old l.toFinset := Finset.disjoint_left.mpr fun {z} hz h =>
    Bool.noConfusion ((mem_filter.mp hz).2.symm.trans (arr z (List.mem_toFinset.mp h)).1)
  unfold count
  rw [← List.toFinset_card_of_nodup nd,← card_union_of_disjoint dis]
  refine card_le_card fun z m => mem_filter.mpr ⟨mem_univ _,?_⟩
  exact (mem_union.mp m).elim (fun p => has z (mem_filter.mp p).2)
    (fun p => (arr z (List.mem_toFinset.mp p)).2)

omit [DecidableEq V] in
theorem credit_one (rise : count s + 1 ≤ count t)
    {price : ℕ} (amt : price + 16*p.dir.bank ≤ tariff r a + 16*q.dir.bank) :
    price + credit p s r a ≤ credit q t r a := by
  have h := Nat.mul_le_mul_left (tariff r a) rise
  rw [Nat.mul_add,Nat.mul_one] at h
  unfold credit
  omega

variable [Field F] [DecidableEq F]

theorem Fields.length (h : Fields p c s) (a : c.Core s)
    {j i : ℕ} (atSlot : c.model.vl s j i = some x) :
    (p.word x).line.length = 2*j := by
  obtain ⟨lab,eq⟩ := a.ord.slots _ _ _ atSlot
  rw [h.word _ lab]
  exact eq ▸ a.mass x lab

end UMP.UnitSearch
