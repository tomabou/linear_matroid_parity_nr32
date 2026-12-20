import UMP.HIShellIndexShape
import UMP.HIShellIndexWidth

/-!
# Storing only the basic-by-nonbasic rectangle

The two copies of each physical option have the same side. Along a chain
this side alternates, including on empty levels. The skew table is recovered
from a single rectangle, without storing the two same-side zero blocks.
-/
namespace UMP.HI.Face.Stair.Layout
open Finset Matrix Shell.Chain Sum
variable {I E F : Type} {n r : ℕ} {L : I → ℕ} {m : Menu I n}
    {tip : I → ℕ} [Field F]

def exterior (tip : I → ℕ) : Coord I E r → ℕ
  | inl i => 1 - tip i
  | inr (inl p) => if p.2.1 % 2 = tip p.1 then 1 else 0
  | inr (inr _) => 1

def color (tip : I → ℕ) : Shell.Chain.V (Choice I E) (Fin r) → ℕ
  | inl p => if p.2.1 % 2 = tip p.1 then 1 else 0
  | inr t => exterior tip (inr t)

variable [DecidableEq I]

/-- Only the existence of one admissible exit-side bit is needed for
each nonzero local vector. Its value is forced by the parity. -/
theorem exterior_local [Zero E] {g : Fin n → I} {s : Selection n}
    {x : I → Selection n → E} (bits : ∀ i, tip i ≤ 1)
    (one : ∀ i (P : Selection n), P ⊆ block g i → 0 < P.card → x i P ≠ 0 →
      ∃ u : ℕ, u ≤ 1 ∧ 2*(P ∩ s).card + tip i = P.card + u) :
    LocalSides x g s (exterior (r := r) tip) := by
  intro i P sub h ne
  obtain ⟨u,hu,term⟩ := one i P sub h ne
  have := bits i
  simp only [exterior]
  split <;> omega

private theorem forced_colors (bits : ∀ i, tip i ≤ 1)
    (u v : Shell.Chain.V (Choice I E) (Fin r))
    (e : forced Prod.fst (fun p => p.2.1) u v = true) :
    color tip u + color tip v = 1 := by
  rcases u with p|u <;> rcases v with q|(q|z) <;> try contradiction
  obtain ⟨same,adj⟩ := of_decide_eq_true e
  change q.1 = p.1 at same
  change q.2.1 + 1 = p.2.1 at adj
  have := bits p.1
  simp only [color,exterior,same]
  split <;> split <;> omega

omit [DecidableEq I] in
private theorem ordinary (bits : ∀ i, tip i ≤ 1)
    (u : Shell.Chain.V (Choice I E) (Fin r))
    (e : ¬ later (fun p => p.2.1) u = true) :
    color tip u = exterior tip (project Prod.fst u) := by
  rcases u with p|u
  · have : p.2.1 = 0 := by simpa [later] using e
    have := bits p.1
    simp only [color,project,Sum.map_inl,exterior]
    split <;> omega
  · rfl

variable {B : Table I E F r}

theorem full_bipartite (bits : ∀ i, tip i ≤ 1)
    (bi : Complementary 1 (exterior tip) B) : Complementary 1 (color tip) (full B) := by
  intro u v ne
  simp only [full,expanded,of_apply] at ne
  split at ne
  · split at ne
    · exact forced_colors bits u v (by assumption)
    · contradiction
  · split at ne
    · split at ne
      · rw [add_comm]
        exact forced_colors bits v u (by assumption)
      · contradiction
    · rw [ordinary bits u (by assumption),ordinary bits v (by assumption)]
      exact bi _ _ ne

theorem full_skew (skew : ∀ i j, B i j = -B j i)
    (u v : Shell.Chain.V (Choice I E) (Fin r)) : full B u v = - full B v u := by
  have both (a b : Shell.Chain.V (Choice I E) (Fin r))
      (hb : later (fun p => p.2.1) b = true) :
      forced Prod.fst (fun p => p.2.1) a b = false := by
    rcases a with a|a <;> rcases b with b|b <;> first | rfl | contradiction
  simp only [full,expanded,of_apply]
  by_cases hu : later (fun p => p.2.1) u = true
  · by_cases hv : later (fun p => p.2.1) v = true
    · rw [ite_eq_left hu,ite_eq_left hv,both u v hv,both v u hu]
      simp
    · rw [ite_eq_left hu,ite_eq_right hv,ite_eq_left hu]
      split <;> simp
  · by_cases hv : later (fun p => p.2.1) v = true
    · rw [ite_eq_right hu,ite_eq_left hv,ite_eq_left hv]
      split <;> simp
    · rw [ite_eq_right hu,ite_eq_right hv,ite_eq_right hv,ite_eq_right hu]
      exact skew _ _

def row : Row L m tip r → Cell L m r := choose Subtype.val id

def col : Col L m tip → Cell L m r
  | inl p => inl p.val
  | inr p => inr (inl p.val)

def classify (bits : ∀ i, tip i ≤ 1) : Cell L m r → Row L m tip r ⊕ Col L m tip
  | inl p => if h : paid tip p then inl (inl ⟨p,h⟩)
              else inr (inl ⟨p,by unfold paid at h; change offset p % 2 = 1 - tip p.1; have := bits p.1; omega⟩)
  | inr (inl p) => if h : paid tip p then inl (inr (inl ⟨p,h⟩))
                   else inr (inr ⟨p,by unfold paid at h; change offset p % 2 = 1 - tip p.1; have := bits p.1; omega⟩)
  | inr (inr v) => inl (inr (inr v))

omit [DecidableEq I] in
theorem classify_roundtrip (bits : ∀ i, tip i ≤ 1) (u : Cell L m r) :
    Sum.elim row col (classify bits u) = u := by
  rcases u with p|(p|v)
  · simp only [classify]; split <;> rfl
  · simp only [classify]; split <;> rfl
  · rfl

def recover (M : Matrix (Row L m tip r) (Col L m tip) F) :
    Matrix (Row L m tip r ⊕ Col L m tip) (Row L m tip r ⊕ Col L m tip) F :=
  fromBlocks 0 M (-M.transpose) 0

variable [Zero E] (x : I → Selection n → E)

omit [DecidableEq I] in
theorem row_color (u : Row L m tip r) : color tip (locate x (row u)) = 1 := by
  rcases u with p|(p|v)
  · exact ite_eq_left p.property
  · exact ite_eq_left p.property
  · rfl

omit [DecidableEq I] in
theorem col_color (bits : ∀ i, tip i ≤ 1) (u : Col L m tip) :
    color tip (locate x (col (r := r) u)) = 0 := by
  rcases u with p|p
  all_goals
    have := bits p.val.1
    have e := p.property
    change offset p.val % 2 = 1 - tip p.val.1 at e
    change (if offset p.val % 2 = tip p.val.1 then 1 else 0) = 0
    split <;> omega

theorem read_rectangle (bits : ∀ i, tip i ≤ 1)
    (bi : Complementary 1 (exterior tip) B) (skew : ∀ i j, B i j = -B j i) :
    let M := table B x L m
    (recover (M.submatrix (row (tip := tip)) col)).submatrix (classify bits)
      (classify bits) = M := by
  intro M
  have eq : recover (M.submatrix (row (tip := tip)) col) =
      M.submatrix (Sum.elim row col) (Sum.elim row col) := by
    ext u v
    rcases u with i|i <;> rcases v with j|j
    · change 0 = full B (locate x (row i)) (locate x (row j))
      by_contra ne
      have e := full_bipartite bits bi _ _ (Ne.symm ne)
      rw [row_color,row_color] at e
      omega
    · rfl
    · exact (full_skew skew (locate x (col i)) (locate x (row j))).symm
    · change 0 = full B (locate x (col i)) (locate x (col j))
      by_contra ne
      have e := full_bipartite bits bi _ _ (Ne.symm ne)
      rw [col_color x bits,col_color x bits] at e
      omega
  rw [eq,submatrix_submatrix]
  ext i j
  simp only [submatrix_apply,Function.comp_apply,classify_roundtrip]

end UMP.HI.Face.Stair.Layout
