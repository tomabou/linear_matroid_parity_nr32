import UMP.HIPivotProofQuiet
import UMP.HIHitBand

/-! # Arbitrary rectangular exchanges on the opening chart

Keep the columns of the desired selection in basis coordinates. Every
common input column is a unit column. Removing such a column and its
own row leaves every remaining entry unchanged.
-/

namespace UMP.HI.Peel
open Frozen Finset
variable {V F : Type} [DecidableEq V] [Field F] {A : V → V → F}
    {R C J : Finset V}

theorem strip_units (rows : J ⊆ R) (cols : J ⊆ C)
    (unit : ∀ j ∈ J, ∀ i ∈ R, A i j = if i = j then 1 else 0) :
    Free A R C ↔ Free A (R \ J) (C \ J) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    have m := mem_insert_self j J
    have h := unit j m
    have nz : A j j ≠ 0 := by simp [h j (rows m)]
    rw [ih ((subset_insert _ _).trans rows) ((subset_insert _ _).trans cols)
      (fun i mi => unit i (mem_insert_of_mem mi)),sdiff_insert,sdiff_insert]
    let p : Pivot V := ⟨j,j,true⟩
    refine (free_pivot (B := A) (p := p) nz (mem_sdiff.mpr ⟨rows m,hj⟩)
      (mem_sdiff.mpr ⟨cols m,hj⟩)).trans (free_congr ?_)
    intro x hx y _
    obtain ⟨ne,a⟩ := mem_erase.mp hx
    simp [p,Pivot.eliminate,h x (mem_sdiff.mp a).1,ne]

end UMP.HI.Peel

namespace UMP.HI.Opening
open Dictionary Config Cover Finset Reverse Augment Peel
variable {F : Type} [Field F] {n r N : ℕ} {s v : UMP.Selection n}
  {Z : Finset (Fin r)} {A : PairMatrix F r n}

def ends (r N : ℕ) (s : UMP.Selection n) : Finset (Vertex n r (N+1)) :=
  (s ×ˢ (univ : Finset Bool)).image Sum.inl

@[simp] theorem ends_real (p : Fin n × Bool) : Sum.inl p ∈ ends r N s ↔ p.1 ∈ s := by
  simp [ends]

@[simp] theorem ends_other (z) : Sum.inr z ∉ ends r N s := by simp [ends]

def atRow (N : ℕ) : Index s Z → Vertex n r (N+1)
  | .inl (i,b) => .inl (i.val,b)
  | .inr i => unitRow n N i

theorem row_names :
    univ.image (atRow (s := s) (Z := Z) N) = ends r N s ∪ Z.image (unitRow n N) := by
  ext z
  simp only [mem_image,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨(⟨i,b⟩|i),rfl⟩
    · exact .inl ((ends_real _).mpr i.property)
    · exact .inr ⟨i,i.property,rfl⟩
  · rintro (m|⟨i,hi,rfl⟩)
    · obtain ⟨⟨i,b⟩,h,rfl⟩ := mem_image.mp m
      exact ⟨.inl (⟨i,(mem_product.mp h).1⟩,b),rfl⟩
    · exact ⟨.inr ⟨i,hi⟩,rfl⟩

def atCol (v : UMP.Selection n) (r N : ℕ) (i : ↥v × Bool) : ↥(ends r N v) :=
  ⟨.inl (i.1.val,i.2),(ends_real _).mpr i.1.property⟩

theorem col_bij : Function.Bijective (atCol v r N) := by
  constructor
  · rintro ⟨⟨i,hi⟩,b⟩ ⟨⟨j,hj⟩,c⟩ e
    simpa [atCol] using e
  · rintro ⟨z,m⟩
    obtain ⟨⟨i,b⟩,h,rfl⟩ := mem_image.mp m
    exact ⟨(⟨i,(mem_product.mp h).1⟩,b),rfl⟩

noncomputable def expanded (h : Completed A s Z) (N : ℕ)
    (x y : Vertex n r (N+1)) :=
  if y ∈ ends r N s then if x = y then (1 : F) else 0 else padded h (N+1) x y

theorem entry (h : Completed A s Z) (i : Index s Z) (p : Fin n × Bool) :
    expanded h N (atRow N i) (.inl p) = fundamental h i p := by
  obtain ⟨j,b⟩ := p
  by_cases m : j ∈ s
  · have e := unit_column h (⟨j,m⟩,b) i
    rw [e]
    rcases i with ⟨⟨k,hk⟩,d⟩|z <;>
      simp [expanded,atRow,unitRow,m,eq_comm]
  · rcases i with ⟨⟨k,hk⟩,d⟩|⟨z,hz⟩ <;>
      simp [expanded,atRow,unitRow,padded, *]

theorem expanded_iff (h : Completed A s Z) :
    Free (expanded h N) (ends r N s ∪ Z.image (unitRow n N)) (ends r N v) ↔
      Independent A v := by
  rw [free_iff (atRow (s := s) (Z := Z) N) row_names]
  let f := fun p : ↥(ends r N v) => fun i => expanded h N (atRow (s := s) (Z := Z) N i) p.val
  change LinearIndependent F f ↔ LinearIndependent F (columns A v)
  let e := Equiv.ofBijective (atCol v r N) col_bij
  rw [← linearIndependent_equiv e]
  have eq : f ∘ e = h.basis.equivFun.toLinearMap ∘ columns A v := by
    funext p i
    exact entry h i (p.1.val,p.2)
  rw [eq]
  exact ⟨LinearIndependent.of_comp _,fun hv =>
    hv.map' _ (LinearMap.ker_eq_bot.mpr h.basis.equivFun.injective)⟩


theorem rectangular (h : Completed A s Z) :
    Free (padded h (N+1)) (ends r N (s \ v) ∪ Z.image (unitRow n N)) (ends r N (v \ s)) ↔
      Independent A v := by
  let R := ends r N s ∪ Z.image (unitRow n N)
  let J := ends r N (s ∩ v)
  have rows : J ⊆ R := by
    rintro (p|p) m
    · exact mem_union_left _ ((ends_real p).mpr (mem_inter.mp ((ends_real p).mp m)).1)
    · exact (ends_other _ m).elim
  have cols : J ⊆ ends r N v := by
    rintro (p|p) m
    · exact (ends_real p).mpr (mem_inter.mp ((ends_real p).mp m)).2
    · exact (ends_other _ m).elim
  have unit : ∀ j ∈ J, ∀ i ∈ R, expanded h N i j = if i = j then 1 else 0 := by
    rintro (p|p) m i _
    · have a := (mem_inter.mp ((ends_real p).mp m)).1
      simp [expanded,a]
    · exact (ends_other _ m).elim
  have rs : R \ J = ends r N (s \ v) ∪ Z.image (unitRow n N) := by
    ext z
    cases z <;> simp [R,J,unitRow]; tauto
  have cs : ends r N v \ J = ends r N (v \ s) := by
    ext z
    cases z <;> simp [J]; tauto
  rw [← expanded_iff (N := N) h,strip_units rows cols unit,rs,cs]
  refine free_congr ?_
  rintro i _ (p|p) m
  · have a := (mem_sdiff.mp ((ends_real p).mp m)).2
    simp [expanded,a]
  · exact (ends_other _ m).elim

variable [DecidableEq F]

theorem opening_iff (hs : Independent A s) :
    Free (chartAt A s N) (ends r N (s \ v) ∪ (Blocks.active A s).image (unitRow n N))
      (ends r N (v \ s)) ↔ Independent A v := by
  have h := (Certified.table_spec hs).1
  rw [chartAt_eq h]
  exact rectangular h

end UMP.HI.Opening
