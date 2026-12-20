import UMP.UnitPositions

/-!
# Refining a partition by one scalar comparison

The name of a class is always an input label. For each truth value
keep a separate scratch array, indexed by the old name. A passing
label overwrites the current representative, and a failing label
targets the invalid address n. The write order resolves all ties.
The code uses only the original scalar instructions.
-/
namespace UMP.UnitCost.Split
variable {F : Type} [Field F] [DecidableEq F] {n r m q : ℕ}

structure Test (F : Type) where
  side : Bool
  letter : F

abbrev Names := Array ℕ
abbrev Row := ℕ × Names
abbrev Request := Row × ℕ
abbrev Tables := Row × Names × Names
abbrev Lookup := Tables × ℕ

def get (a : Names) (i : ℕ) := a[i]?.getD 0

variable (A : PairMatrix F r n) (d : Test F)

def flag (i j : ℕ) := decide (cell A i j d.side - d.letter = 0)

def probe : Code F Request Bool :=
  let ix : Code F Request (ℕ × ℕ) := .both (.pipe .fst .fst) .snd
  let x : Code F Request F := .pipe (.both ix (.bit d.side)) .entry
  .pipe (.pipe (.both x (.scalar d.letter)) .sub) .isZero

def previous : Code F Request ℕ :=
  .pipe (.both (.both (.pipe .fst .snd) .snd) .zero) .read

def address (p : Bool) : Code F Request ℕ :=
  if p then .branch (probe d) previous .pairs else .branch (probe d) .pairs previous

def edit (p : Bool) : Code F (Request × Names) (ℕ × ℕ) :=
  .pipe .fst (.both (address d p) .snd)

def scratch (p : Bool) : Code F Row Names :=
  .edits .pairs .zero .pairs (edit d p)

def target (p : Bool) (w : Row) (j : ℕ) :=
  if flag A d w.1 j = p then get w.2 j else n

def touch (p : Bool) (w : Row) (i : ℕ) (s : Names) :=
  let z := (edit d p).run A ((w,i),s)
  (s.setIfInBounds z.1.1 z.1.2,z.2+2)

theorem probe_run (w : Row) (i : ℕ) :
    (probe d).run A (w,i) = (flag A d w.1 i,17) := by
  rfl

theorem touch_spec (p : Bool) (w : Row) (i : ℕ) (s : Names) :
    let z := touch A d p w i s
    z.1 = s.setIfInBounds (target A d p w i) i ∧ z.2 ≤ 40 := by
  cases p <;> cases h : flag A d w.1 i <;>
    simp [touch,edit,address,Code.run,probe_run,previous,target,h,get]

def sweep (p : Bool) (w : Row) (m : ℕ) :=
  iterate (touch A d p w) (List.range m) (Positions.blank n)

theorem iterate_last {X : Type} (p : ℕ → X → X × ℕ) (l : List ℕ) (i : ℕ) (s : X) :
    let u := iterate p l s
    let v := p i u.1
    iterate p (l ++ [i]) s = (v.1,u.2+(v.2+2)) := by
  induction l generalizing s with
  | nil =>
    simp only [List.nil_append,iterate,Prod.mk.injEq,true_and]
    omega
  | cons j js ih =>
    simp only [List.cons_append,iterate,ih,Nat.add_assoc]

theorem sweep_next (p : Bool) (w : Row) (m : ℕ) :
    let u := sweep A d p w m
    let v := sweep A d p w (m+1)
    v.1 = u.1.setIfInBounds (target A d p w m) m ∧ v.2 ≤ u.2 + 42 := by
  have h := touch_spec A d p w m (sweep A d p w m).1
  unfold sweep at *
  rw [List.range_succ,iterate_last]
  exact ⟨h.1,Nat.add_le_add_left (Nat.add_le_add_right h.2 2) _⟩

theorem sweep_spec (p : Bool) (w : Row) (m : ℕ) :
    let z := sweep A d p w m
    z.1.size = n ∧ z.2 ≤ 1 + 42*m := by
  induction m with
  | zero => simp [sweep,iterate,Positions.blank]
  | succ m ih =>
    obtain ⟨e,b⟩ := sweep_next A d p w m
    exact ⟨by rw [e,Array.size_setIfInBounds,ih.1],by have := ih.2; omega⟩

theorem scratch_spec (p : Bool) (w : Row) :
    let z := (scratch d p).run A w
    z.1 = (sweep A d p w n).1 ∧ z.2 ≤ 6 + 46*n := by
  have h := (sweep_spec A d p w n).2
  simp only [scratch,Code.run,build,Finset.sum_const,Finset.card_range,smul_eq_mul]
  refine ⟨rfl,?_⟩
  change 1+(2+n*(1+3))+1+1+(sweep A d p w n).2 ≤ _
  omega

end UMP.UnitCost.Split
