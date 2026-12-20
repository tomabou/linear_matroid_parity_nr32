import UMP.ShellStaticScan

/-!
# Sparse two-contact scans

Let x be the support of the child column. For the parent it is enough to
read the first |x|+1 nonzero rows. If this omits a parent row, it also
includes a row outside x, yielding the whole second axis. Thus a star of
large degree does not repeat a dense scan at every incident edge.
-/
namespace UMP.Shell.Static
variable {R F : Type*} [Field F]

def thin (x y : List R) := x ++ y.take (x.length+1)

theorem thin_span {f : R → F × F} {x y : List R}
    (hx : ∀ i, i ∈ x ↔ (f i).1 ≠ 0)
    (hy : ∀ i, i ∈ y ↔ (f i).2 ≠ 0)
    (ny : y.Nodup) (i : R) :
    covers (F := F) f (thin x y) (f i) := by
  by_cases h : i ∈ thin x y
  · exact Submodule.subset_span ⟨i,h,rfl⟩
  have z : (f i).1 = 0 := by
    by_contra nz
    exact h (List.mem_append_left _ ((hx i).mpr nz))
  by_cases e : (f i).2 = 0
  · rw [show f i = 0 from Prod.ext z e]
    exact Submodule.zero_mem _
  have hl : x.length + 1 < y.length := by
    by_contra! le
    apply h
    rw [thin,List.take_of_length_le le]
    exact List.mem_append_right _ ((hy i).mpr e)
  obtain ⟨j,hj,out⟩ : ∃ j ∈ y.take (x.length+1), j ∉ x := by
    by_contra! hn
    have sub : y.take (x.length+1) ⊆ x := fun _ hj => hn _ hj
    have nn : (y.take (x.length+1)).Nodup := ny.take
    have := nn.length_le_of_subset sub
    rw [List.length_take,min_eq_left hl.le] at this
    omega
  have zj : (f j).1 = 0 := by
    by_contra nz
    exact out ((hx j).mpr nz)
  have nj := (hy j).mp (List.mem_of_mem_take hj)
  have mul : ((f i).2 / (f j).2) • f j = f i := by
    ext <;> simp [zj,z,div_mul_cancel₀ _ nj]
  rw [← mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,List.mem_append_right _ hj,rfl⟩)

theorem thin_spec [DecidableEq F] {f : R → F × F} {x y : List R}
    (hx : ∀ i, i ∈ x ↔ (f i).1 ≠ 0)
    (hy : ∀ i, i ∈ y ↔ (f i).2 ≠ 0)
    (ny : y.Nodup) :
    let q := chooseRows f (thin x y)
    q.2 ≤ 4 * x.length + 2 ∧ q.1.length ≤ 2 ∧ q.1 ⊆ x ++ y ∧
    LinearIndependent F (f ∘ q.1.get) ∧
    ∀ i, covers (F := F) f q.1 (f i) := by
  intro q
  have h := chooseRows_spec f (thin x y)
  have le : Submodule.span F (f '' {i | i ∈ thin x y}) ≤
      Submodule.span F (f '' {i | i ∈ q.1}) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact h.span i hi
  refine ⟨h.visits.trans ?_,h.width,?_,h.independent,
    fun i => le (thin_span hx hy ny i)⟩
  · rw [thin,List.length_append,List.length_take]; omega
  · intro i hi
    exact List.mem_append.mpr ((List.mem_append.mp (h.sub hi)).imp id List.mem_of_mem_take)

variable {V : Type*} [AddCommGroup V] [Module F V]
    {J : Type*} [Fintype J] [DecidableEq J]

/-- The row indices are exactly the stored lower basis. No scan over
other prefixes or over other inner witnesses is used. -/
theorem sparse_local_basis [DecidableEq F] (s : R → Entry F V)
    (a b : V →ₗ[F] F) (P : ∀ i, Matrix J (Fin (s i).size ⊕ Unit) F)
    (D : Matrix J J F) (hd : D.det ≠ 0) (x y : List R)
    (hx : ∀ i, i ∈ x ↔ a (s i).read ≠ 0)
    (hy : ∀ i, i ∈ y ↔ b (s i).read ≠ 0)
    (ny : y.Nodup) :
    let u := fun i => (s i).read
    let q := chooseRows (coordinates a b ∘ u) (thin x y)
    let ray := fun i => (s i).extend a b (P i) D
    q.2 ≤ 4 * x.length + 2 ∧ q.1.length ≤ 2 ∧ q.1 ⊆ x ++ y ∧
    LinearIndependent F (ray ∘ q.1.get) ∧
    ∀ i : Entry F V, i.read ∈ Submodule.span F (Set.range u) →
    ∀ (k : ℕ) (Q : Matrix (Fin k) (Fin i.size ⊕ Unit) F) (H : Matrix (Fin k) (Fin k) F),
      covers (F := F) ray q.1 (i.extend a b Q H) := by
  intro u q ray
  let T := coordinates a b
  have hx' (i : R) : i ∈ x ↔ ((T ∘ u) i).1 ≠ 0 := by simpa [T,u] using hx i
  have hy' (i : R) : i ∈ y ↔ ((T ∘ u) i).2 ≠ 0 := by simpa [T,u] using hy i
  obtain ⟨vis,w,sub,_,_⟩ := thin_spec hx' hy' ny
  have real (i : R) : ∃ c : Fˣ, ray i = c • T (u i) :=
    ⟨Units.mk0 D.det hd,Entry.extend_eq _ _ _ _ _⟩
  have scan := chooseRows_spec (T ∘ u) (thin x y)
  obtain ⟨ind,span⟩ := Chosen.lift (T ∘ u) LinearMap.id scan ray (fun i _ => real i)
  have inc : Submodule.span F (Set.range u) ≤
      (Submodule.span F ((T ∘ u) '' {i | i ∈ thin x y})).comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact thin_span hx' hy' ny i
  refine ⟨vis,w,sub,ind,fun i hi k Q H => ?_⟩
  rw [Entry.extend_eq]
  exact span (T i.read) (inc hi) H.det

end UMP.Shell.Static
