import UMP.ReservePair
import UMP.CoverClauses

/-!
# Reading representative keys from a completed fundamental matrix

For a deletion set D in the current selection S, the projection to
rows D and active singleton rows has kernel exactly span(S \ D).
After all length-one gains are blocked the sheared first column vanishes
on the singleton rows. Only its 2|D| remaining entries form the key.
-/

namespace UMP.Reserve
open Dictionary Augment Cover Submodule Module Finset

variable {F : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n}
  {s x : Selection n} {Z : Finset (Fin r)}

def row (hx : x ⊆ s) : Index x Z → Index s Z
  | .inl (i,b) => .inl (⟨i.val,hx i.property⟩,b)
  | .inr z => .inr z

noncomputable def project (h : Completed A s Z) (hx : x ⊆ s) :
    (Fin r → F) →ₗ[F] (Index x Z → F) where
  toFun v i := h.basis.equivFun v (row hx i)
  map_add' u v := by ext i; simp
  map_smul' c v := by ext i; simp

theorem project_ker (h : Completed A s Z) (hx : x ⊆ s) :
    LinearMap.ker (project h hx) = space A (s \ x) := by
  apply le_antisymm
  · intro v hv
    have hz (i : Index x Z) : h.basis.repr v (row hx i) = 0 :=
      congrFun (LinearMap.mem_ker.mp hv) i
    rw [← h.basis.sum_repr v]
    apply Submodule.sum_mem
    intro i _
    cases i with
    | inl p =>
      rcases p with ⟨j,b⟩
      by_cases hj : j.val ∈ x
      · have he : h.basis.repr v (.inl (j,b)) = 0 := hz (.inl (⟨j.val,hj⟩,b))
        rw [he,zero_smul]
        exact zero_mem _
      · apply Submodule.smul_mem
        rw [h.basis_apply]
        exact col_mem A (mem_sdiff.mpr ⟨j.property,hj⟩) b
    | inr z =>
      have he : h.basis.repr v (.inr z) = 0 := hz (.inr z)
      rw [he,zero_smul]
      exact zero_mem _
  · apply span_le.mpr
    rintro _ ⟨⟨⟨j,hj⟩,b⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hj
    change fundamental h (row hx i) (j,b) = 0
    have hcol := unit_column h (⟨j,hs⟩,b) (row hx i)
    exact hcol.trans (ite_eq_right (by
      rcases i with ⟨k,c⟩|z
      · intro he
        have he' : j = k.val := congrArg (fun p : ↥s × Bool => p.1.val) (Sum.inl.inj he)
        exact hn (he'.symm ▸ k.property)
      · simp [row]))

variable [DecidableEq F]

def key (M : Three.Data s Z F) (hx : x ⊆ s) (j : Fin n) (i : ↥x × Bool) :=
  let q := Three.choice M j
  M (row hx (.inl i)) (j,q.1) + q.2 * M (row hx (.inl i)) (j,!q.1)

def vector (M : Three.Data s Z F) (hx : x ⊆ s) (j : Fin n) (i : Index x Z) :=
  M (row hx i) (j,!(Three.choice M j).1)

theorem read_upper (h : Completed A s Z) (hx : x ⊆ s) :
    vector (fundamental h) hx =
      fun j => project h hx (upper A (Three.choice (fundamental h)) j) := rfl

theorem read_lower (h : Completed A s Z) (hx : x ⊆ s) (hb : Three.Blocked A s)
    {j : Fin n} (hj : j ∉ s) :
    project h hx (lower A (Three.choice (fundamental h)) j) =
      Sum.elim (key (fundamental h) hx j) (fun _ => 0) := by
  rw [lower,map_add,map_smul]
  funext i
  cases i with
  | inl p => rfl
  | inr z => exact Three.pick_zero h hb hj z

theorem same_key (h : Completed A s Z) (hx : x ⊆ s) (hb : Three.Blocked A s)
    {i j : Fin n} (hi : i ∉ s) (hj : j ∉ s)
    (he : key (fundamental h) hx i = key (fundamental h) hx j) :
    lower A (Three.choice (fundamental h)) i - lower A (Three.choice (fundamental h)) j ∈
      space A (s \ x) := by
  rw [← project_ker h hx,LinearMap.mem_ker,map_sub,read_lower h hx hb hi,
    read_lower h hx hb hj,he,sub_self]

end UMP.Reserve
