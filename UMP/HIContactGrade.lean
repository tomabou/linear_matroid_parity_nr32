import UMP.HIContactCut

/-!
# Splitting a shortest exchange into integer levels

On each positive cut, the unique crossing has a prescribed orientation.
It is measured by the row excess of the selected vertices in the cut.
Correct the signed price by the sum of these oriented cut weights. Every
edge of every surviving term now has endpoints of the same grade. All
quantities used by the filter are read directly from the chart and the
vertex set, independently of the matching or the determinant.
-/

namespace UMP.Frozen.Chart
open Finset
variable {V F ι : Type*} [DecidableEq V] {D : Chart V} {base : V → Bool}
  {U H : Finset V} {M : Finset (V × V)} {e : V × V}

def excess (base : V → Bool) (U H : Finset V) : ℤ :=
  ∑ z ∈ U, if base z then hit H z else - hit H z

def offset (D : Chart V) (base : V → Bool) (U : Finset V) (z : V) : ℤ :=
  ∑ H ∈ D.cuts, D.weight H * (excess base U H * hit H z)

def grade (D : Chart V) (base : V → Bool) (U : Finset V) (z : V) : ℤ :=
  (if base z then D.price z else -D.price z) - 2 * D.offset base U z

def byGrade [Zero F] (D : Chart V) (base : V → Bool) (U : Finset V)
    (A : V → V → F) (x y : V) : F :=
  if D.grade base U x = D.grade base U y then A x y else 0

theorem byGrade_ne [Zero F] {A : V → V → F} {x y : V}
    (h : D.byGrade base U A x y ≠ 0) :
    D.grade base U x = D.grade base U y ∧ A x y ≠ 0 := by
  unfold byGrade at h
  split at h
  · exact ⟨by assumption,h⟩
  · contradiction

variable [Fintype V]

theorem Tight.excess_eq (h : D.Tight M) (m : Matches U M)
    (bi : ∀ a ∈ M, base a.1 = true ∧ base a.2 = false)
    (hh : H ∈ D.cuts) (me : e ∈ M) (cr : Cross H e) :
    excess base U H = hit H e.1 - hit H e.2 := by
  obtain ⟨w,_,only⟩ := h.unique_crossing hh
  have eq := only e ⟨me,cr⟩
  unfold excess
  rw [← sum_hit U]
  simp_rw [← show ∀ x, degree M x = hit U x from m]
  rw [sum_degree,endpointSum,sum_eq_single_of_mem e me]
  · simp [(bi e me).1,(bi e me).2,sub_eq_add_neg]
  · intro a ma ne
    have no : a.1 ∈ H ↔ a.2 ∈ H :=
      by_contra fun t => ne ((only a ⟨ma,t⟩).trans eq.symm)
    simp [(bi a ma).1,(bi a ma).2,hit,no]

theorem Tight.equal_grade (h : D.Tight M) (m : Matches U M)
    (bi : ∀ a ∈ M, base a.1 = true ∧ base a.2 = false) (me : e ∈ M) :
    D.grade base U e.1 = D.grade base U e.2 := by
  have dist : D.dist e.1 e.2 = D.offset base U e.1 - D.offset base U e.2 := by
    rw [Chart.dist,offset,offset,← sum_sub_distrib]
    apply sum_congr rfl
    intro H hh
    by_cases cr : Cross H e
    · rw [h.excess_eq m bi hh me cr]
      by_cases a : e.1 ∈ H <;> by_cases b : e.2 ∈ H <;>
        simp [hit,Cross,a,b] at cr ⊢
    · have same : e.1 ∈ H ↔ e.2 ∈ H := not_not.mp cr
      simp [hit,Cross,same]
  have price := D.price_edge e.1 e.2
  rw [h.1 _ me,dist] at price
  simp only [grade,(bi e me).1,(bi e me).2,Bool.false_eq_true,↓reduceIte]
  omega

variable [Fintype ι] [DecidableEq ι] [Field F] {L : Selection V ι}
    {A : V → V → F} {S : Support V} {s : ℕ}

theorem Admissible.term_grade (h : D.Admissible S) (hA : D.Feasible A)
    (hL : L.vertices = S.vertices) (hs : S.singles.card = 2 * s)
    (hlen : (S.real.card : ℤ) = s * D.d)
    (bi : ∀ x y, A x y ≠ 0 → base x = true ∧ base y = false)
    {σ : Equiv.Perm ι} (term : L.term A σ ≠ 0) :
    ∀ i, D.grade base L.vertices (L.row (σ i)) = D.grade base L.vertices (L.col i) := by
  have t := (h.term_equality hA hL hs term).2.mp hlen
  exact fun i => t.equal_grade (L.matches_vertices σ)
    (fun a ma => bi _ _ (L.term_nonzero term ma)) (e := L.edge σ i)
    (mem_image_of_mem _ (mem_univ i))

theorem Admissible.filter_term (h : D.Admissible S) (hA : D.Feasible A)
    (hL : L.vertices = S.vertices) (hs : S.singles.card = 2 * s)
    (hlen : (S.real.card : ℤ) = s * D.d)
    (bi : ∀ x y, A x y ≠ 0 → base x = true ∧ base y = false) (σ : Equiv.Perm ι) :
    L.term (D.byGrade base L.vertices A) σ = L.term A σ := by
  by_cases g : ∀ i, D.grade base L.vertices (L.row (σ i)) =
      D.grade base L.vertices (L.col i)
  · unfold Selection.term
    congr 1
    exact prod_congr rfl fun i _ => ite_eq_left (g i)
  · have a : L.term A σ = 0 :=
      by_contra fun nz => g (h.term_grade hA hL hs hlen bi nz)
    rw [a]
    by_contra nz
    exact g fun i => (byGrade_ne (L.term_nonzero nz (e := L.edge σ i)
      (mem_image_of_mem _ (mem_univ i)))).1

theorem Admissible.det_byGrade (h : D.Admissible S) (hA : D.Feasible A)
    (hL : L.vertices = S.vertices) (hs : S.singles.card = 2 * s)
    (hlen : (S.real.card : ℤ) = s * D.d)
    (bi : ∀ x y, A x y ≠ 0 → base x = true ∧ base y = false) :
    (L.minor (D.byGrade base L.vertices A)).det = (L.minor A).det := by
  rw [L.det_sum,L.det_sum]
  exact sum_congr rfl fun σ _ => h.filter_term hA hL hs hlen bi σ

end UMP.Frozen.Chart
