import UMP.HIPivotPool

/-!
# Restricted pivot writes

For HI 4.61–4.62, expose the two possible entrances on the arms.
With the tip and retiring vertex omitted, the numerical update then
requires at most three rows or three columns. The proof charges the
cardinality of the write set, independent of the ambient name space.
-/

namespace UMP.HI.Step2
open Finset

variable {V F : Type} [Field F] {base : V → Bool} {A : V → V → F}
  {d : Step2 V} {x y : V} {u : Finset V}

/-- Only the entrances themselves can see the predecessor. -/
def Two (d : Step2 V) (A : V → V → F) (a b : V) :=
  ∀ x, d.old x → d.inside x = true → Adj A x d.c → x = a ∨ x = b

theorem Two.ordinary {S : Type} {m : Model S V} {s : S} {o : Model.Tree V} {a b : V}
    (ord : m.Ordered s A o) (branch : m.Branch s o d)
    (arms : ∀ x, d.old x → d.inside x = true → o.upper x = x →
      o.parent x = d.c → ¬o.labeled x → x = a ∨ x = b) : d.Two A a b := by
  intro x hx hi e
  obtain ⟨eq,upper,nl⟩ := ord.child branch hx hi e
  exact arms x hx hi upper eq nl

theorem Two.immediate {a b : V}
    (line : ∀ x, d.old x → d.inside x = true → x = a ∨ x = b) : d.Two A a b :=
  fun x hx hi _ => line x hx hi

variable [DecidableEq V] {a b : V}

/-- Generate only the rectangle on the shorter dimension of the change.
Intersect with w to omit inactive cells even if an entrance is retired. -/
def targets (d : Step2 V) (w : Finset V) (a b : V) : Finset V :=
  ({d.bud,a,b} : Finset V) ∩ w

def writes (d : Step2 V) (base : V → Bool) (w : Finset V) (a b : V) : Finset (V × V) :=
  if d.tipRow then part base 0 w ×ˢ d.targets w a b
  else d.targets w a b ×ˢ part base 1 w

theorem writes_card (d : Step2 V) (base : V → Bool) (w : Finset V) (a b : V) :
    (d.writes base w a b).card ≤
      3 * (if d.tipRow then (part base 0 w).card else (part base 1 w).card) := by
  have cap : (d.targets w a b).card ≤ 3 := by
    apply (card_le_card (inter_subset_left : d.targets w a b ⊆ {d.bud,a,b})).trans
    exact (card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  unfold writes
  split
  · rw [card_product,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ cap
  · rw [card_product]
    exact Nat.mul_le_mul_right _ cap

theorem Two.support (two : d.Two A a b) (valid : d.Valid base A)
    (tip : d.tip ∉ u) (hx : x ∈ u) (hy : y ∈ u)
    (diff : d.after A x y ≠ A x y) :
    (x,y) ∈ d.writes base u a b := by
  have side : base x = true ∧ base y = false := by
    by_cases nz : A x y ≠ 0
    · exact valid.bip _ _ nz
    exact valid.preserved _ _ (by rwa [not_not.mp nz] at diff)
  have hit : (x ∈ d.targets u a b ∧ base x = !d.tipRow) ∨
      (y ∈ d.targets u a b ∧ base y = !d.tipRow) := by
    by_cases xb : x = d.bud
    · exact .inl ⟨mem_inter.mpr ⟨by simp [xb],hx⟩,xb.symm ▸ valid.sideB⟩
    by_cases yb : y = d.bud
    · exact .inr ⟨mem_inter.mpr ⟨by simp [yb],hy⟩,yb.symm ▸ valid.sideB⟩
    have xo : d.old x := ⟨xb,fun eq => tip (eq ▸ hx)⟩
    have yo : d.old y := ⟨yb,fun eq => tip (eq ▸ hy)⟩
    have pick : ∀ z, z ∈ u → d.old z → d.inside z = true → Adj A z d.c →
        z ∈ d.targets u a b ∧ base z = !d.tipRow := by
      intro z hz old inside e
      have vz := two z old inside e
      refine ⟨mem_inter.mpr ⟨by simp [vz],hz⟩,?_⟩
      have ne := valid.bip.flip e
      rw [valid.side] at ne
      cases h : base z <;> cases t : d.tipRow <;> simp_all
    rcases changed xo yo diff with q | q
    · exact .inl (pick x hx xo q.1 q.2.2.1)
    · exact .inr (pick y hy yo q.1 q.2.2.1)
  unfold writes
  split
  · next t =>
    have target := hit.resolve_left (fun h => by simp [t,side.1] at h)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,by simp [side.1]⟩,target.1⟩
  · next t =>
    have target := hit.resolve_right (fun h => by simp [t,side.2] at h)
    exact mem_product.mpr ⟨target.1,mem_filter.mpr ⟨hy,by simp [side.2]⟩⟩

def patch (d : Step2 V) (base : V → Bool) (w : Finset V) (a b : V) (A : V → V → F)
    (x y : V) := if (x,y) ∈ d.writes base w a b then d.after A x y else A x y

theorem Two.patch_eq (two : d.Two A a b) (valid : d.Valid base A)
    (tip : d.tip ∉ u) (hx : x ∈ u) (hy : y ∈ u) :
    d.patch base u a b A x y = d.after A x y := by
  unfold patch
  split
  · rfl
  · next h => exact (Classical.byContradiction fun n => h (two.support valid tip hx hy n)).symm

end UMP.HI.Step2

namespace UMP.HI.Step2
open Frozen Finset

variable {V F : Type} [Field F] [DecidableEq V] {A B : V → V → F}
  {d : Step2 V} {x y a b : V} {u : Finset V} {base : V → Bool}

/-- Read only active positions and zero-fill the reserved names. -/
def restricted (u : Finset V) (B : V → V → F) (i j : V) :=
  if i ∈ u ∧ j ∈ u then B i j else 0

/-- The sparse implementation can start with just the previous
active rectangle. In particular it never needs to recover deleted
tip or retired entries. -/
theorem Two.active (two : d.Two A a b) (valid : d.Valid base A)
    (hc : d.c ∈ u) (hg : d.g ∈ u) (hb : d.bud ∉ u) (ht : d.tip ∉ u)
    (stored : ∀ i ∈ u, ∀ j ∈ u, B i j = A i j)
    (hx : x ∈ d.swap u) (hy : y ∈ d.swap u) :
    d.patch base (d.swap u) a b (restricted u B) x y = d.after A x y := by
  have neq : d.tip ≠ d.bud :=
    fun eq => valid.preserved.flip valid.bud_tip (congrArg base eq.symm)
  have tip : d.tip ∉ d.swap u := by simp [swap,neq,ht]
  have agree : ∀ i ∈ insert d.bud u, ∀ j ∈ insert d.bud u, restricted u B i j = A i j := by
    intro i hi j hj
    rcases mem_insert.mp hi with rfl | old
    · rw [restricted,ite_eq_right (fun h => hb h.1)]
      exact Eq.symm (Classical.byContradiction fun n => valid.emptyB j (.inl n))
    rcases mem_insert.mp hj with rfl | old'
    · rw [restricted,ite_eq_right (fun h => hb h.2)]
      exact Eq.symm (Classical.byContradiction fun n => valid.emptyB i (.inr n))
    · exact (ite_eq_left ⟨old,old'⟩).trans (stored i old j old')
  have sub : d.swap u ⊆ insert d.bud u := insert_subset_insert d.bud (erase_subset _ _)
  have row : d.copy.row ∈ insert d.bud u := by
    cases e : d.tipRow <;> simp [copy,e,hc,hg]
  have col : d.copy.col ∈ insert d.bud u := by
    cases e : d.tipRow <;> simp [copy,e,hc,hg]
  rw [← two.patch_eq valid tip hx hy]
  unfold patch
  split
  · unfold after Insertion.update
    split <;> split <;>
      simp only [Insertion.insert, Insertion.copiedRow, Insertion.copiedColumn,
        agree _ row _ col,agree _ (sub hx) _ col,agree _ row _ (sub hy),agree _ (sub hx) _ (sub hy)]
  · exact agree _ (sub hx) _ (sub hy)

end UMP.HI.Step2
