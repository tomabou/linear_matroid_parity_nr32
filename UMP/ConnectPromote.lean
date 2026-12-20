import UMP.ConnectLevel

/-!
# Promoting the smaller tree and its internal candidates

After the cut the surviving upper forest is a sublist up to order of
the lower forest U. Retain it outside the chosen component and use
all of U inside. Thus every promoted internal non-tree edge has its
endpoints connected at the higher level, while all components outside
the chosen side retain their previous size bound.
-/

namespace UMP.Connect
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]
    {U B : List (Edge V)} {H : State V} {r x y : V}

def promote (U : List (Edge V)) (r : V) (H : State V) (B : List (Edge V)) : State V :=
  ⟨U.filter fun v => decide (v ∈ H.tree ∨ v.1 ∈ part U r), B ++ H.spare⟩

theorem promote_sub (U : List (Edge V)) (r : V) (H : State V) (B : List (Edge V)) :
    (promote U r H B).tree ⊆ U :=
  fun _ hv => (List.mem_filter.mp hv).1

theorem keep_higher (ht : H.tree ⊆ U) :
    H.tree ⊆ (promote U r H B).tree := by
  intro v hv
  exact List.mem_filter.mpr ⟨ht hv,decide_eq_true (.inl hv)⟩

theorem one_side (hx : x ∈ part U r) (hy : y ∈ part U r) :
    Reach (promote U r H B).tree x y := by
  intro f hf
  let g : V → Prop := fun z => if z ∈ part U r then f z else False
  have hg : Quiet U g := by
    intro e he
    have hs := (Reach.edge he).side r
    by_cases ha : e.1 ∈ part U r
    · have hm : e ∈ (promote U r H B).tree :=
        List.mem_filter.mpr ⟨he,decide_eq_true (.inr ha)⟩
      simp only [g,ha,hs.mp ha,ite_true,hf _ hm]
    · simp [g,ha,mt hs.mpr ha]
  have he := (mem_part.mp hx).symm.trans (mem_part.mp hy) g hg
  simpa only [g,hx,hy,ite_true] using he

theorem other_side (hx : x ∉ part U r)
    (hr : Reach (promote U r H B).tree x y) : Reach H.tree x y := by
  have hy := mt ((hr.mono (promote_sub ..)).side r).mpr hx
  intro f hf
  let g : V → Prop := fun z => if z ∈ part U r then False else f z
  have hg : Quiet (promote U r H B).tree g := by
    intro e he
    obtain ⟨hu,ho⟩ := List.mem_filter.mp he
    have hs := (Reach.edge hu).side r
    by_cases ha : e.1 ∈ part U r
    · simp [g,ha,hs.mp ha]
    · have hm : e ∈ H.tree := (of_decide_eq_true ho).resolve_right ha
      simp only [g,ite_eq_right ha,ite_eq_right (mt hs.mpr ha),hf _ hm]
  simpa only [g,ite_eq_right hx,ite_eq_right hy] using hr g hg

theorem promote_valid (hu : Forest U) (hh : Valid H) (ht : H.tree ⊆ U)
    (hb : ∀ e ∈ B, e.1 ∈ part U r ∧ e.2 ∈ part U r) : Valid (promote U r H B) := by
  refine ⟨hu.filter _,?_⟩
  intro v hv
  rcases List.mem_append.mp hv with he|he
  · exact one_side (hb _ he).1 (hb _ he).2
  · exact (hh.spans v he).mono (keep_higher ht)

theorem promote_bound {N i : ℕ} (hh : Bound N (i+1) H.tree)
    (hs : 2^(i+1) * (part U r).card ≤ N) :
    Bound N (i+1) (promote U r H B).tree := by
  intro x
  by_cases hx : x ∈ part U r
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hs
    intro y hy
    exact (((mem_part.mp hy).mono (promote_sub ..)).side r).mp hx
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (hh x)
    intro y hy
    exact mem_part.mpr (other_side hx (mem_part.mp hy))

end UMP.Connect
