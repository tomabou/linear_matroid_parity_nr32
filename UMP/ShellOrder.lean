import UMP.ShellCharts

/-!
# Arbitrary order and a genuine nonzero matching

The test row and the columns can have independent original orders. Their
relative sign is constant on the full projected vector, over every field.
A nonzero vector also supplies an actual matching in the complementary
matrix before deleting the test row.
-/
namespace UMP.Shell.Fold

open Matrix

variable {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def readBack (cols : I ≃ J) : (J → F) →ₗ[F] (I → F) where
  toFun x i := x (cols i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Two independent reorderings contribute a single common sign. -/
theorem slot_reindex (M : Matrix I I F) (r : I) (rows cols : I ≃ J) :
    readBack cols (Restore.slotCofactor (M.reindex rows cols) (rows r)) =
    ((Equiv.Perm.sign (cols.trans rows.symm) : ℤ) : F) • Restore.slotCofactor M r := by
  ext j
  change ((M.reindex rows cols).updateRow (rows r) (Pi.single (cols j) 1)).det =
    ((Equiv.Perm.sign (cols.trans rows.symm) : ℤ) : F) * (M.updateRow r (Pi.single j 1)).det
  rw [← det_reindex]
  congr 1
  ext i k
  simp only [Matrix.reindex_apply,Matrix.updateRow_apply,Matrix.submatrix_apply,
    Pi.single_apply,Equiv.symm_apply_eq]

theorem slot_orientation (M : Matrix I I F) (r : I) (rows cols : I ≃ J)
    (embed : (I → F) →ₗ[F] V) :
    ∃ d : F, d ≠ 0 ∧ embed (Restore.slotCofactor M r) =
      d • (embed.comp (readBack cols)) (Restore.slotCofactor (M.reindex rows cols) (rows r)) := by
  let a := Equiv.Perm.sign (cols.trans rows.symm)
  have ha : ((a : ℤ) : F) ≠ 0 := (a.isUnit.map (Int.castRingHom F)).ne_zero
  refine ⟨_,inv_ne_zero ha,?_⟩
  rw [LinearMap.comp_apply,slot_reindex,map_smul,inv_smul_smul₀ ha]

/-- Existence of a true nonzero product is deduced from the full signed
cofactor, even in positive characteristic. It is not used as a converse. -/
theorem slot_matching (M : Matrix I I F) (r : I)
    (embed : (I → F) →ₗ[F] V) (hn : embed (Restore.slotCofactor M r) ≠ 0) :
    ∃ σ : Equiv.Perm I, ∀ i, (σ i ≠ r → M (σ i) i ≠ 0) ∧
      (σ i = r → embed (Pi.single i 1) ≠ 0) := by
  obtain ⟨z,hz⟩ := Module.Projective.exists_dual_ne_zero F hn
  rw [← det_probe, Matrix.det_apply'] at hz
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  refine ⟨σ,fun i => ?_⟩
  have hi := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hs)) i (Finset.mem_univ i)
  rw [Matrix.updateRow_apply] at hi
  constructor
  · intro h
    rw [ite_eq_right h] at hi
    exact hi
  · intro h hz'
    rw [ite_eq_left h,probe,hz',map_zero] at hi
    exact hi rfl

private theorem pair_links {T : Type*} (D : ℕ) (l : List T) (x y : T → ℕ)
    (h : ∀ i ∈ l, x i + y i = D) :
    ∃ m : List (Fin (D+1)), (l.map x ++ l.map y).Perm (links D m) := by
  induction l with
  | nil => exact ⟨[],List.Perm.refl []⟩
  | cons i l ih =>
    have hi := h i List.mem_cons_self
    obtain ⟨m,hm⟩ := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    refine ⟨⟨x i,by omega⟩ :: m,?_⟩
    change (x i :: (l.map x ++ y i :: l.map y)).Perm (x i :: (D-x i) :: links D m)
    rw [show D-x i = y i by omega]
    exact (List.perm_middle.trans (hm.cons _)).cons _

/-- The actual permutation of a nonzero minor yields the matched-ends
premise in the fold argument. R lists the original rows without the
test row. The list of all columns is enumerated in the order r :: R. -/
theorem slot_matched {A : Type*} {D f : ℕ} {p : List ℕ} {s : List (Gate D A)}
    (M : Matrix I I F) (r : I) (embed : (I → F) →ₗ[F] V)
    (hn : embed (Restore.slotCofactor M r) ≠ 0)
    (R : List I) (nd : (r::R).Nodup) (cover : ∀ i, i ∈ r::R)
    (row col : I → ℕ)
    (levels : (p ++ s.flatMap Gate.ends).Perm ((r::R).map col ++ R.map row))
    (tight : ∀ i j, i ≠ r → M i j ≠ 0 → col j + row i = D)
    (terminal : ∀ j, embed (Pi.single j 1) ≠ 0 → col j = f) :
    Matched p [f] s := by
  obtain ⟨σ,hσ⟩ := slot_matching M r embed hn
  have columns : (r :: R).Perm ((r :: R).map σ.symm) := by
    apply (List.perm_ext_iff_of_nodup nd (nd.map σ.symm.injective)).mpr
    intro i
    exact ⟨fun _ => List.mem_map.mpr ⟨σ i,cover _,σ.symm_apply_apply i⟩,fun _ => cover i⟩
  have ht := terminal (σ.symm r) ((hσ _).2 (σ.apply_symm_apply r))
  obtain ⟨m,hm⟩ := pair_links D R (col ∘ σ.symm) row (by
    intro i hi
    have hne : i ≠ r := by
      intro heq
      subst i
      exact (List.nodup_cons.mp nd).1 hi
    apply tight _ _ hne
    have h := (hσ (σ.symm i)).1
    rw [σ.apply_symm_apply] at h
    exact h hne)
  have hc := levels.trans ((columns.map col).append_right _)
  rw [List.map_map,List.map_cons,Function.comp_apply,ht,List.cons_append] at hc
  exact ⟨m,hc.trans (hm.cons _)⟩

/-- Raw complementary chart at one support. The labels and tightness are
conditions on positions and entries, with no chosen matching. -/
def Loaded {A : Type*} {D : ℕ} (F : Type*) [Field F] [Module F V]
    (p f : ℕ) (s : List (Gate D A)) (v : V) : Prop :=
  ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) F) (r : Fin n)
    (embed : (Fin n → F) →ₗ[F] V) (a : F) (R : List (Fin n)) (row col : Fin n → ℕ),
    v = a • embed (Restore.slotCofactor M r) ∧ (r::R).Nodup ∧ (∀ i, i ∈ r::R) ∧
    ([p] ++ s.flatMap Gate.ends).Perm ((r::R).map col ++ R.map row) ∧
    (∀ i j, i ≠ r → M i j ≠ 0 → col j + row i = D) ∧
    (∀ j, embed (Pi.single j 1) ≠ 0 → col j = f)

theorem Loaded.matched {A : Type*} {D p f : ℕ} {s : List (Gate D A)} {v : V}
    (h : Loaded F p f s v) (hn : v ≠ 0) : Matched [p] [f] s := by
  obtain ⟨n,M,r,embed,a,R,row,col,rfl,nd,cover,level,tight,term⟩ := h
  exact slot_matched M r embed (fun hz => hn (by rw [hz,smul_zero]))
    R nd cover row col level tight term

variable {A E K : Type*} [DecidableEq E] {D p m : ℕ}

/-- A physical log uses independently ordered matrices at the two supports.
Only object sizes and refinements of level intervals are recorded. -/
def MatrixLog (F A : Type*) [Field F] [Module F V] (D p m : ℕ)
    (P : Finset E) (w : Finset E → V)
    (direct : E → Option ℕ) (inside : K → Finset E) (base : K → ℕ) : Prop :=
  ∃ old : List (Gate D A), Loaded F p m old (w P) ∧
  ∀ Q, P ⊆ Q → w Q ≠ 0 → ∃ new s : List (Gate D A),
    Loaded F p (p + Q.card) new (w Q) ∧ Refine new (old ++ s) ∧
    (∀ x ∈ s,
      (∃ e ∈ Q, e ∉ P ∧ direct e = some x.t ∧ x.u = x.t+1 ∧ 2*x.t < D) ∨
      (∃ i, base i + (P ∩ inside i).card = x.t ∧ base i + (Q ∩ inside i).card = x.u ∧
        (x.t+x.u < D ∨ x.t ≤ m))) ∧
    (∀ e u, e ∉ P → direct e = some u → e ∈ Q → ∃ x ∈ s, x.t = u) ∧
    (∀ i, Q ∩ inside i ≠ P ∩ inside i → ∃ x ∈ s, x.t = base i + (P ∩ inside i).card)

theorem MatrixLog.snapshots {P : Finset E} {w : Finset E → V}
    {direct : E → Option ℕ} {inside : K → Finset E} {base : K → ℕ}
    (h : MatrixLog F A D p m P w direct inside base) (hn : w P ≠ 0) :
    Snapshots A D p m P w direct inside base := by
  obtain ⟨old,ho,hlog⟩ := h
  intro Q sub hnq
  obtain ⟨new,s,hnew,ref,hs⟩ := hlog Q sub hnq
  exact ⟨s,⟨old,new,ho.matched hn,hnew.matched hnq,ref⟩,hs⟩

end UMP.Shell.Fold
