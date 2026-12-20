import UMP.UnitIndexPair

/-! # Physical keys composed from a fixed number of scalar fields -/

namespace UMP.UnitCost.DirectIndex
open UnitSearch UnitWall Sparse
set_option synthInstance.maxSize 4096
variable {K X Y F : Type} [Field F] [DecidableEq F] {n r N m : ℕ} (A : PairMatrix F r n)


/-- An unbounded address is used only to specify injectivity. Computation
is by the clipped routine even when a missing key would be too large. -/
structure Layout (K : Type) where
  addr : K → ℕ
  inj : Function.Injective addr
  fee : ℕ
  apply : ∀ {G : Type} [Field G] [DecidableEq G] {s t : ℕ},
    PairMatrix G s t → ℕ → K → ℕ × ℕ
  correct : ∀ {G : Type} [Field G] [DecidableEq G] {s t : ℕ}
    (B : PairMatrix G s t) (cap : ℕ) (x : K),
    (apply B cap x).1 = min cap (addr x) ∧ (apply B cap x).2 ≤ fee

namespace Layout

def scalar : Layout ℕ where
  addr := id
  inj := Function.injective_id
  fee := 5
  apply B m i := (Code.plusTo.run B (m,i,0)).map id (· + 3)
  correct _ _ _ := ⟨rfl,le_rfl⟩

/-- Project an existing fixed tuple and pay for the projections. -/
def map (d : Layout X) (g : K → X) (inj : Function.Injective g) (price : ℕ) : Layout K where
  addr := d.addr ∘ g
  inj := d.inj.comp inj
  fee := d.fee+price
  apply B m x := (d.apply B m (g x)).map id (· + price)
  correct B m x := ⟨(d.correct B m (g x)).1,Nat.add_le_add_right (d.correct B m (g x)).2 _⟩

def fin (w : ℕ) := scalar.map (@Fin.val w) Fin.val_injective 1
def flag := scalar.map Bool.toNat (by rintro (_|_) (_|_) <;> simp) 4
def unit := scalar.map (fun _ : Unit => 0) (fun _ _ _ => Subsingleton.elim _ _) 1

def both (p : Layout X) (q : Layout Y) : Layout (X × Y) where
  addr x := Nat.pair (p.addr x.1) (q.addr x.2)
  inj := by
    intro x y h
    obtain ⟨a,b⟩ := Nat.pair_eq_pair.mp h
    exact Prod.ext (p.inj a) (q.inj b)
  fee := p.fee+q.fee+26
  apply B m x :=
    let a := p.apply B m x.1
    let b := q.apply B m x.2
    let c := pairStep B m a.1 b.1
    (c.1,a.2+b.2+c.2+6)
  correct B m x := by
    obtain ⟨a,v⟩ := p.correct B m x.1
    obtain ⟨b,w⟩ := q.correct B m x.2
    dsimp only
    rw [a,b]
    obtain ⟨e,h⟩ := pairStep_eq B m (p.addr x.1) (q.addr x.2)
    exact ⟨e,by omega⟩

def either (p : Layout X) (q : Layout Y) : Layout (X ⊕ Y) where
  addr
    | .inl x => p.addr x+p.addr x
    | .inr y => q.addr y+q.addr y+1
  inj := by
    rintro (x|y) (a|b) h <;> dsimp only at h
    · exact congrArg Sum.inl (p.inj (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (q.inj (by omega))
  fee := max p.fee q.fee+16
  apply B m x :=
    let a := Sum.elim (p.apply B m) (q.apply B m) x
    let b := bitStep B m a.1 x.isRight
    (b.1,a.2+b.2+4)
  correct B m x := by
    cases x with
    | inl x =>
      obtain ⟨e,h⟩ := p.correct B m x
      dsimp only [Sum.elim,Sum.isRight]
      rw [e,bitStep_eq]
      exact ⟨rfl,by dsimp only; omega⟩
    | inr y =>
      obtain ⟨e,h⟩ := q.correct B m y
      dsimp only [Sum.elim,Sum.isRight]
      rw [e,bitStep_eq]
      exact ⟨rfl,by dsimp only; omega⟩

def opt (p : Layout X) :=
  (unit.either p).map (fun x : Option X => match x with
    | none => .inl ()
    | some v => .inr v) (by rintro (_|_) (_|_) <;> simp) 4

end Layout

end UMP.UnitCost.DirectIndex
