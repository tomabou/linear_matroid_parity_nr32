import UMP.ShellStaticBorder

/-!
# A static two-contact scan using genuine prefix records

A nonzero pair, then a nonzero minor against it. Only the labels of the
winning prefixes are returned. Cost here is the exact number of row tests.
-/
namespace UMP.Shell.Static
variable {R F : Type*} [Field F]

def seek (p : R → Bool) : List R → Option R × ℕ
  | [] => (none,0)
  | i :: l => if p i then (some i,1)
    else let q := seek p l; (q.1,q.2+1)

theorem seek_spec (p : R → Bool) (l : List R) :
    (seek p l).1 = l.find? p ∧ (seek p l).2 ≤ l.length := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    by_cases h : p i = true
    · simp [seek,h]
    · simp [seek,h,ih]

def wedge (x y : F × F) : F := x.1 * y.2 - x.2 * y.1

def chooseRows [DecidableEq F] (f : R → F × F) (l : List R) : List R × ℕ :=
  let q := seek (fun i => decide (f i ≠ 0)) l
  match q.1 with
  | none => ([],q.2)
  | some i =>
    let t := seek (fun j => decide (wedge (f i) (f j) ≠ 0)) l
    (i :: t.1.toList, q.2 + t.2)

private theorem proportional {x y : F × F} (hx : x ≠ 0) (h : wedge x y = 0) :
    ∃ c : F, c • x = y := by
  have e := sub_eq_zero.mp h
  by_cases hz : x.1 = 0
  · have hn : x.2 ≠ 0 := fun hn => hx (Prod.ext hz hn)
    refine ⟨y.2 / x.2, Prod.ext ?_ ?_⟩
    · rw [hz,zero_mul] at e
      simp [hz,(mul_eq_zero.mp e.symm).resolve_left hn]
    · simp [div_mul_cancel₀ _ hn]
  · refine ⟨y.1 / x.1, Prod.ext ?_ ?_⟩
    · simp [div_mul_cancel₀ _ hz]
    · change y.1 / x.1 * x.2 = _
      rw [div_mul_eq_mul_div,div_eq_iff hz,mul_comm y.1,← e,mul_comm]

private theorem two_span (M : Submodule F (F × F)) {x y : F × F}
    (h : wedge x y ≠ 0) (hx : x ∈ M) (hy : y ∈ M) (z : F × F) : z ∈ M := by
  have eq : wedge x y • z = wedge z y • x + wedge x z • y := by
    ext <;> simp [wedge] <;> ring
  have mem : wedge x y • z ∈ M := eq.symm ▸ M.add_mem (M.smul_mem _ hx) (M.smul_mem _ hy)
  simpa only [inv_smul_smul₀ h] using M.smul_mem (wedge x y)⁻¹ mem

def covers {V : Type*} [AddCommGroup V] [Module F V] (f : R → V) (l : List R)
    (v : V) : Prop := v ∈ Submodule.span F (f '' {i | i ∈ l})

structure Chosen (f : R → F × F) (l : List R) (q : List R × ℕ) : Prop where
  visits : q.2 ≤ 2 * l.length
  width : q.1.length ≤ 2
  sub : q.1 ⊆ l
  independent : LinearIndependent F (f ∘ q.1.get)
  span : ∀ i ∈ l, covers (F := F) f q.1 (f i)

theorem chooseRows_spec [DecidableEq F] (f : R → F × F) (l : List R) :
    Chosen f l (chooseRows f l) := by
  let p (i : R) := decide (f i ≠ 0)
  obtain ⟨hp,cp⟩ := seek_spec p l
  change Chosen f l (match (seek p l).1 with
    | none => ([],(seek p l).2)
    | some i =>
        let t := seek (fun j => decide (wedge (f i) (f j) ≠ 0)) l
        (i :: t.1.toList, (seek p l).2 + t.2))
  rw [hp]
  cases h : l.find? p with
  | none =>
    refine ⟨by dsimp; omega,by simp,List.nil_subset _,?_,?_⟩
    · change LinearIndependent F (fun k : Fin 0 => f (([] : List R).get k))
      exact linearIndependent_empty_type
    intro i hi
    have hz : f i = 0 := by simpa [p] using List.find?_eq_none.mp h i hi
    rw [hz]
    exact Submodule.zero_mem _
  | some i =>
    have hi := List.mem_of_find?_eq_some h
    have hn : f i ≠ 0 := by simpa [p] using List.find?_some h
    let t (j : R) := decide (wedge (f i) (f j) ≠ 0)
    obtain ⟨ht,ct⟩ := seek_spec t l
    change Chosen f l (i :: (seek t l).1.toList,(seek p l).2 + (seek t l).2)
    rw [ht]
    cases e : l.find? t with
    | none =>
      refine ⟨by dsimp; omega,by simp,by simpa using hi,?_,?_⟩
      · change LinearIndependent F (fun k : Fin 1 => f ([i].get k))
        exact (linearIndependent_unique_iff).mpr hn
      intro j hj
      have hz : wedge (f i) (f j) = 0 := by simpa [t] using List.find?_eq_none.mp e j hj
      obtain ⟨c,hc⟩ := proportional hn hz
      rw [← hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i,List.mem_cons_self,rfl⟩)
    | some j =>
      have hj := List.mem_of_find?_eq_some e
      have w : wedge (f i) (f j) ≠ 0 := by simpa [t] using List.find?_some e
      refine ⟨by dsimp; omega,by simp,by simp [hi,hj],?_,?_⟩
      · change LinearIndependent F (f ∘ [i,j].get)
        apply linearIndependent_fin2.mpr
        change f j ≠ 0 ∧ ∀ c : F, c • f j ≠ f i
        constructor
        · intro eq
          exact w (by simp [eq,wedge])
        · intro c eq
          apply w
          rw [← eq]
          simp [wedge]
          ring
      intro k _
      apply two_span _ w
      · exact Submodule.subset_span ⟨i,List.mem_cons_self,rfl⟩
      · exact Submodule.subset_span ⟨j,by simp,rfl⟩


variable {V : Type*} [AddCommGroup V] [Module F V]

theorem Chosen.lift {l : List R} {q : List R × ℕ}
    (u : R → V) (T : V →ₗ[F] F × F)
    (h : Chosen (T ∘ u) l q) (x : R → F × F)
    (real : ∀ i ∈ q.1, ∃ c : Fˣ, x i = c • T (u i)) :
    LinearIndependent F (x ∘ q.1.get) ∧
    ∀ w, covers (F := F) u l w → ∀ c : F, covers (F := F) x q.1 (c • T w) := by
  constructor
  · have each (i : Fin q.1.length) := real _ (List.get_mem q.1 i)
    choose c hc using each
    have eq : x ∘ q.1.get = fun i => c i • T (u (q.1.get i)) := funext hc
    rw [eq]
    exact h.independent.units_smul c
  let M := Submodule.span F (x '' {i | i ∈ q.1})
  have inc : Submodule.span F ((T ∘ u) '' {i | i ∈ q.1}) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨c,hc⟩ := real i hi
    have mem : x i ∈ M := Submodule.subset_span ⟨i,hi,rfl⟩
    rw [hc] at mem
    simpa using M.smul_mem (↑c⁻¹ : F) mem
  have le : Submodule.span F (u '' {i | i ∈ l}) ≤ M.comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact inc (h.span i hi)
  exact fun _ hw c => M.smul_mem c (le hw)

/-- A mathematical witness for a genuine lower support. The two contacts
are evaluated on its stored vector, not by computing determinants in the
scan. Different support sizes may use different square index types. -/
structure Entry (F V : Type*) [Field F] [AddCommGroup V] [Module F V] where
  size : ℕ
  M : Matrix (Fin size) (Fin size) F
  r : Fin size
  e : (Fin size → F) →ₗ[F] V

def Entry.read (i : Entry F V) : V := i.e (Restore.slotCofactor i.M i.r)

def coordinates (a b : V →ₗ[F] F) : V →ₗ[F] F × F := turn a b (0,1) (1,0)

@[simp] theorem coordinates_apply (a b : V →ₗ[F] F) (w : V) :
    coordinates a b w = (a w,-b w) := by
  ext <;> simp [coordinates,turn]

variable {J : Type*} [Fintype J] [DecidableEq J]

def Entry.extend (i : Entry F V) (a b : V →ₗ[F] F)
    (P : Matrix J (Fin i.size ⊕ Unit) F) (D : Matrix J J F) : F × F :=
  exposed i.M i.r i.e a b (0,1) (1,0) P D

theorem Entry.extend_eq (i : Entry F V) (a b : V →ₗ[F] F)
    (P : Matrix J (Fin i.size ⊕ Unit) F) (D : Matrix J J F) :
    i.extend a b P D = D.det • coordinates a b i.read := exposed_eq _ _ _ _ _ _ _ _ _

/-- For a single retained two-terminal edge, or a central pair with
empty interior, choose actual prefixes by two scans and evaluate their
true joined cofactors. All other interiors, even singular ones, are
covered whenever the incoming prefix is in the lower span. -/
theorem local_basis [DecidableEq F] (s : R → Entry F V) (l : List R)
    (a b : V →ₗ[F] F) (P : ∀ i, Matrix J (Fin (s i).size ⊕ Unit) F)
    (D : Matrix J J F) (hd : D.det ≠ 0) :
    let u := fun i => (s i).read
    let q := chooseRows (coordinates a b ∘ u) l
    let x := fun i => (s i).extend a b (P i) D
    q.2 ≤ 2 * l.length ∧ q.1.length ≤ 2 ∧ q.1 ⊆ l ∧
    LinearIndependent F (x ∘ q.1.get) ∧
    ∀ i : Entry F V, covers (F := F) u l i.read →
    ∀ (k : ℕ) (Q : Matrix (Fin k) (Fin i.size ⊕ Unit) F) (H : Matrix (Fin k) (Fin k) F),
      covers (F := F) x q.1 (i.extend a b Q H) := by
  intro u q x
  have h := chooseRows_spec (coordinates a b ∘ u) l
  have real (i : R) : ∃ c : Fˣ, x i = c • coordinates a b (u i) :=
    ⟨Units.mk0 D.det hd,Entry.extend_eq _ _ _ _ _⟩
  obtain ⟨ind,span⟩ := Chosen.lift u (coordinates a b) h x (fun i _ => real i)
  refine ⟨h.visits,h.width,h.sub,ind,fun i hi k Q H => ?_⟩
  rw [Entry.extend_eq]
  exact span _ hi H.det

end UMP.Shell.Static
