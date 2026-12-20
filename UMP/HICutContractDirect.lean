import UMP.HICutContractIndex

/-! # The unrestricted contract on a normalized direct pair partition

This does not implement the complementary level invariant for a compressed shell.
It gives the fully unpivoted reference surface to which that surface must compare.
-/

namespace UMP.HI.Face.Stair.Direct
open Finset Matrix Sum Dictionary Reverse Augment
open scoped symmDiff

variable {n r : ℕ} {s t Q : Selection n} {Z D W : Finset (Fin r)}
    {F : Type} [Field F] {A : PairMatrix F r n}

noncomputable def raw (h : Completed A s Z) (i j : Origin n r) :=
  padded h 1 (embed n r 1 i) (embed n r 1 j)

def point : Coord (Fin n) F r → Origin n r
  | inl i => inl (i,false)
  | inr (inl (i,_,_)) => inl (i,true)
  | inr (inr z) => inr z

def scale : Coord (Fin n) F r → F
  | inl _ => 1
  | inr (inl (_,_,z)) => z
  | inr (inr _) => 1

def exposure (_ : Fin n) (_ : Selection n) : F := 1

noncomputable def table (h : Completed A s Z) : Table (Fin n) F F r :=
  Matrix.of fun i j => scale i *
    (scale j * (raw h (point i) (point j) - raw h (point j) (point i)))

theorem law (h : Completed A s Z) : Law (table h) := by
  constructor
  · intro i j
    simp only [table,of_apply]
    ring
  · intro i
    simp [table]
  · refine ⟨fun i _ u => (LinearMap.id : F →ₗ[F] F).smulRight
      (scale u * (raw h (inl (i,true)) (point u) - raw h (point u) (inl (i,true)))),?_⟩
    intro i j u z
    rfl

theorem read (h : Completed A s Z) (i j : Ends (size id Q) D) :
    boundary (table h) exposure id (size id Q) D Q i j =
      raw h (mark i) (mark j) - raw h (mark j) (mark i) := by
  have ident (p : Ends (size id Q) D) :
      point (site (exposure (F := F)) id (size id Q) D Q p) = mark p ∧
      scale (site (exposure (F := F)) id (size id Q) D Q p) = (1 : F) := by
    rcases p with ⟨a|a|a,_⟩ <;> exact ⟨rfl,rfl⟩
  simp only [boundary,submatrix_apply,table,of_apply,(ident i).1,(ident j).1,
    (ident i).2,(ident j).2,one_mul]

noncomputable def rect (h : Completed A s Z) (t : Selection n) (W : Finset (Fin r)) :
    Matrix ↥(removed s t Z W) (Fresh s t) F :=
  (fundamental h).submatrix Subtype.val name

theorem old_zero (h : Completed A s Z) (i : Origin n r) (j : Index s Z) :
    raw h i (source j) = 0 := by
  rcases i with ⟨a,b⟩|a <;> rcases j with ⟨⟨c,hc⟩,d⟩|c <;>
    simp [raw,source,embed,padded, *]

theorem fresh_zero (h : Completed A s Z) (i : Fresh s t) (j : Origin n r) :
    raw h (inl (name i)) j = 0 := by
  have m := (mem_sdiff.mp i.1.property).2
  rcases j with a|a <;> simp [raw,embed,padded,name,m]

theorem key_entry (h : Completed A s Z) (i j : Both s t Z W) :
    raw h (key i) (key j) - raw h (key j) (key i) = skew (rect h t W) i j := by
  have cross (u : ↥(removed s t Z W)) (v : Fresh s t) :
      raw h (source u.val) (inl (name v)) = rect h t W u v :=
    starts_padded h _ _ (mem_sdiff.mp v.1.property).2
  cases i <;> cases j <;> simp [key,old_zero,cross,fresh_zero,skew]

/-- Includes arbitrary dimension mismatches and singular minors. -/
theorem exact_exchange (h : Completed A s Z) (sub : W ⊆ Z) (t : Selection n) :
    PivotOK h t W ↔
      (boundary (table h) exposure id (size id (s ∆ t)) (Z \ W) (s ∆ t)).det ≠ 0 := by
  obtain ⟨e,he⟩ := align s t Z W
  have eq : (boundary (table h) exposure id (size id (s ∆ t)) (Z \ W) (s ∆ t)).submatrix e e =
      skew (rect h t W) := by
    ext i j
    rw [submatrix_apply,read,he,he,key_entry]
  rw [← det_submatrix_equiv_self e,eq,skew_iff,PivotOK,and_iff_right sub]
  rfl

theorem contracts (h : Completed A s Z) (a : ℕ) :
    Contracts (table h) id exposure h a := by
  rintro _ W sub _ Q _ _ rfl
  have test := exact_exchange h sub (s ∆ Q)
  rwa [symmDiff_symmDiff_cancel_left] at test

end UMP.HI.Face.Stair.Direct
