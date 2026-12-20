import UMP.WallSkip

/-! # Aggregate cost in materialized lengths

At most one slot per positive wall is free of charges to real basis
pairs. A laminar cardinality argument bounds the number of these
exceptional slots even for a long chain with inherited tips.
-/

namespace UMP.Frozen.Chart
open Finset

variable {V : Type} [DecidableEq V]

/-- Deleting x loses at most two members of a laminar family under the
image operation. Only the singleton and one larger set can collide. -/
private theorem erase_cost (x : V) (S : Finset (Finset V))
    (lam : ∀ A ∈ S, ∀ B ∈ S, ∀ y ∈ A, y ∈ B → A ⊆ B ∨ B ⊆ A) :
    S.card ≤ (S.image (fun A => A.erase x)).card + 2 := by
  let B := S.filter fun A => x ∈ A ∧ A.erase x ∈ S
  have small : (B.erase {x}).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro A a C c
    obtain ⟨na,ma⟩ := mem_erase.mp a
    obtain ⟨nc,mc⟩ := mem_erase.mp c
    obtain ⟨hA,xa,eA⟩ := mem_filter.mp ma
    obtain ⟨hC,xc,eC⟩ := mem_filter.mp mc
    have same (U W : Finset V) (nu : U ≠ {x}) (hu : U ∈ S) (xu : x ∈ U)
        (ew : W.erase x ∈ S) (sub : U ⊆ W) : U = W := by
      have non : (U.erase x).Nonempty := by
        by_contra! gone
        apply nu
        rw [← insert_erase xu,gone]
        rfl
      obtain ⟨y,hy⟩ := non
      obtain ⟨ne,yu⟩ := mem_erase.mp hy
      have inc := (lam U hu _ ew y yu (mem_erase.mpr ⟨ne,sub yu⟩)).resolve_left
        (fun h => notMem_erase x W (h xu))
      apply Subset.antisymm sub
      intro z hz
      by_cases t : z = x
      · exact t.symm ▸ xu
      exact inc (mem_erase.mpr ⟨t,hz⟩)
    rcases lam A hA C hC x xa xc with ac|ca
    · exact same A C na hA xa eC ac
    exact (same C A nc hC xc eA ca).symm
  have inj : Set.InjOn (fun A : Finset V => A.erase x) (S \ B : Finset _) := by
    intro A a C c eq
    dsimp only at eq
    obtain ⟨ma,na⟩ := mem_sdiff.mp a
    obtain ⟨mc,nc⟩ := mem_sdiff.mp c
    by_cases xa : x ∈ A
    · by_cases xc : x ∈ C
      · exact erase_injOn' x xa xc eq
      · exact (na (mem_filter.mpr ⟨ma,xa,by rw [eq,erase_eq_of_notMem xc]; exact mc⟩)).elim
    rw [erase_eq_of_notMem xa] at eq
    by_cases xc : x ∈ C
    · exact (nc (mem_filter.mpr ⟨mc,xc,by rw [← eq]; exact ma⟩)).elim
    rwa [erase_eq_of_notMem xc] at eq
  have le : (S \ B).card ≤ (S.image (fun A => A.erase x)).card := by
    rw [← card_image_of_injOn inj]
    exact card_le_card (image_mono _ sdiff_subset)
  have pred := pred_card_le_card_erase (s := B) (a := ({x} : Finset V))
  have diff := card_sdiff_add_card_eq_card (show B ⊆ S from filter_subset _ _)
  omega

private theorem linear_count (U : Finset V) (S : Finset (Finset V))
    (sub : ∀ A ∈ S, A ⊆ U)
    (lam : ∀ A ∈ S, ∀ B ∈ S, ∀ y ∈ A, y ∈ B → A ⊆ B ∨ B ⊆ A) :
    S.card ≤ 2*U.card + 1 := by
  induction U using Finset.induction_on generalizing S with
  | empty =>
    simp only [card_empty,Nat.mul_zero,Nat.zero_add]
    exact card_le_one.mpr fun A a B b =>
      (subset_empty.mp (sub A a)).trans (subset_empty.mp (sub B b)).symm
  | @insert x U hx ih =>
    let E := S.image (fun A => A.erase x)
    have small : ∀ A ∈ E, A ⊆ U := by
      intro A a
      obtain ⟨B,b,rfl⟩ := mem_image.mp a
      simpa [hx] using erase_subset_erase x (sub B b)
    have bound := ih E small (by
      intro A a B b y ya yb
      obtain ⟨C,c,rfl⟩ := mem_image.mp a
      obtain ⟨D,d,rfl⟩ := mem_image.mp b
      exact (lam C c D d y (mem_erase.mp ya).2 (mem_erase.mp yb).2).imp
        (erase_subset_erase x) (erase_subset_erase x))
    have le : S.card ≤ E.card + 2 := erase_cost x S lam
    rw [card_insert_of_notMem hx]
    omega

theorem Laminar.count {D : Chart V} [Fintype V] (lam : D.Laminar)
    (non : ∀ A ∈ D.cuts, A.Nonempty) : D.cuts.card ≤ 2 * Fintype.card V := by
  have empty : ∅ ∉ D.cuts := fun mem => (non _ mem).ne_empty rfl
  have bound := linear_count univ (insert ∅ D.cuts) (fun _ _ => subset_univ _) (by
    intro A a B b y ya yb
    simp only [mem_insert] at a b
    exact lam A (a.resolve_left (show A.Nonempty from ⟨y,ya⟩).ne_empty)
      B (b.resolve_left (show B.Nonempty from ⟨y,yb⟩).ne_empty) y ya yb)
  rw [card_insert_of_notMem empty,card_univ] at bound
  omega

end UMP.Frozen.Chart

namespace UMP.HI.PhaseLink.Reduced.Static
set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell.ChainWidth

variable {F : Type} [Field F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Wall n r N}

theorem cut_count (c : Contacts h t j ps) :
    (cuts s Z t j).card ≤ 2 * (2*n + r + 2*(N+1)) := by
  have count := c.src.lam.count (by
    intro C m
    obtain ⟨q,_,inC,_⟩ := c.reduced_external_buds.split _ m
    exact ⟨q.1,inC⟩)
  simp only [Vertex,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    at count
  exact count.trans (by omega)

omit [Field F] in
theorem limit_basis : limit s Z t j H ≤ 2 * (localSupport s H).card + 1 := by
  have bound : limit s Z t j H ≤ sideCap s Z t j H true :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  apply bound.trans
  unfold sideCap
  exact Nat.add_le_add_left (by cases decide (_ = true) <;> simp) _

/-- Same outputs, with time spent in the local solver charged only at
the trimmed lengths. This count omits the cost of computing the caps. -/
def compactOutput (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (step : Step n r N F) : WallOutput s Z t j × ℕ :=
  let z := compact s Z t j step (scheduleWalls (cuts s Z t j))
  (fun H => z.1 H.val, z.2)

theorem compactOutput_eq (step : Step n r N F) :
    (compactOutput s Z t j step).1 = (output s Z t j (clamped s Z t j step)).1 ∧
    (compactOutput s Z t j step).2 ≤ (output s Z t j (clamped s Z t j step)).2 := by
  obtain ⟨_,nd,_⟩ := schedule_spec (cuts s Z t j)
  simp only [compactOutput,output,compact_eq,compact_count nd,build_charge nd]
  exact ⟨trivial,sum_le_sum fun _ _ => limit_le⟩

theorem compactOutput_bound [DecidableEq F] {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))} (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (step : Step n r N F) :
    (compactOutput s Z t j step).2 ≤ min (n*j) (r*j + 2 * (2*n + r + 2*(N+1))) := by
  refine le_min ((compactOutput_eq step).2.trans (output_charge h good bound hit _)) ?_
  obtain ⟨eq,nd,_⟩ := schedule_spec (cuts s Z t j)
  simp only [compactOutput,compact_count nd,eq]
  refine (sum_le_sum (fun H (_ : H ∈ cuts s Z t j) => limit_basis (s := s) (Z := Z)
    (t := t) (j := j) (H := H))).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one]
  refine Nat.add_le_add ?_ (cut_count (scheduleLog_contacts h good bound hit))
  apply (Nat.mul_le_mul_left 2 (logged_volume h good bound hit s)).trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h.independent.bound

end UMP.HI.PhaseLink.Reduced.Static
