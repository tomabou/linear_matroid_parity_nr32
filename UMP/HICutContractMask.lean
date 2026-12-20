import UMP.HICutContractOrient

/-! # Simultaneous pruning by direction and admissibility at original endpoints -/

namespace UMP.Shell.Contact
open Finset Matrix

structure Gate (V : Type) where
  H : Finset V
  b : Bool
  eligible : V → Bool

namespace Gate
variable {I F V : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq V]
  {M : Matrix I I F} {u v : I → V} {g h : Gate V} {l : List (Gate V)}

def direct (g : Gate V) (x y : V) : Prop :=
  if g.b then y ∈ g.H → x ∈ g.H else x ∈ g.H → y ∈ g.H

def permit (g : Gate V) (x y : V) : Prop :=
  g.direct x y ∧
    (if g.b then x ∈ g.H → y ∉ g.H → g.eligible x = true
     else y ∈ g.H → x ∉ g.H → g.eligible y = true)

def row (g : Gate V) (u v : I → V) := slots g.H (axis g.b u v)

def Valid (g : Gate V) (u v : I → V) (M : Matrix I I F) :=
  Exits (face g.b M) (g.row u v) (g.row v u)
    (offered g.H (axis g.b u v) fun x => g.eligible x = true)

def Respects (g : Gate V) (u v : I → V) (M : Matrix I I F) :=
  ∀ i j, M i j ≠ 0 → g.direct (u i) (v j)

def Balanced (g : Gate V) (u v : I → V) :=
  (g.row u v).card = (g.row v u).card + 1

omit [DecidableEq I] in
private theorem pass {X : V → Bool} {H : Finset V} {σ : Equiv.Perm I} {q : I}
    (a : Through (slots H u) (slots H v) (offered H u fun x => X x = true) σ q) (j : I) :
    (v j ∈ H → u (σ j) ∈ H) ∧ (u (σ j) ∈ H → v j ∉ H → X (u (σ j)) = true) := by
  by_cases e : j = q
  · subst j
    simp only [Through,offered,slots,mem_filter,mem_univ,true_and] at a
    exact ⟨fun _ => a.2.1,fun _ _ => a.1.2⟩
  · have m := a.2.2.2 _ e
    simp only [slots,mem_filter,mem_univ,true_and] at m
    exact ⟨m.mpr,fun r n => (n (m.mp r)).elim⟩

omit [DecidableEq I] in
theorem Valid.permit_edge (a : g.Valid u v M) {σ : Equiv.Perm I}
    (nz : ∀ j, M (σ j) j ≠ 0) (j : I) : g.permit (u (σ j)) (v j) := by
  obtain ⟨q,aq⟩ := a _ (face_nz g.b nz)
  unfold row at aq
  cases e : g.b
  · simpa [permit,direct,e,axis,order] using pass aq (σ j)
  · simpa [permit,direct,e,axis,order] using pass aq j

theorem Valid.singular (a : g.Valid u v M) (bad : ¬g.Balanced u v) : M.det = 0 := by
  rw [← face_det g.b]
  exact Exits.unbalanced a bad

/-- Every constraint sees the *original* endpoint. -/
noncomputable def mask (l : List (Gate V)) (u v : I → V) (M : Matrix I I F) : Matrix I I F :=
  by
    classical
    exact Matrix.of fun i j => if ∀ g ∈ l, g.permit (u i) (v j) then M i j else 0

theorem mask_det (a : ∀ g ∈ l, Valid g u v M) : (mask l u v M).det = M.det := by
  classical
  simp only [Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  by_cases nz : ∀ j, M (σ j) j ≠ 0
  · have eq : ∀ j, mask l u v M (σ j) j = M (σ j) j := fun j =>
      ite_eq_left (fun g m => (a g m).permit_edge nz j)
    simp_rw [eq]
  push Not at nz
  obtain ⟨j,hj⟩ := nz
  have z : mask l u v M (σ j) j = 0 := by simp [mask,hj]
  rw [prod_eq_zero (f := fun i => M (σ i) i) (mem_univ j) hj,
      prod_eq_zero (f := fun i => mask l u v M (σ i) i) (mem_univ j) z]

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
theorem mask_respects (m : g ∈ l) : g.Respects u v (mask l u v M) := by
  classical
  intro i j nz
  simp only [mask,of_apply] at nz
  split at nz
  · rename_i h
    exact (h _ m).1
  exact (nz rfl).elim

/-- A later wall is disjoint or contains the current one. -/
def Before (g h : Gate V) := Disjoint g.H h.H ∨ g.H ⊆ h.H

omit [DecidableEq V] in
theorem Before.same (e : g.Before h) {x y : V} (hx : x ∈ g.H) (hy : y ∈ g.H) :
    x ∈ h.H ↔ y ∈ h.H := by
  rcases e with d | sub
  · exact iff_of_false (disjoint_left.mp d hx) (disjoint_left.mp d hy)
  exact iff_of_true (sub hx) (sub hy)

omit [DecidableEq V] in
theorem Before.internal (e : g.Before h) {x y : V} (hx : x ∈ g.H) (hy : y ∈ g.H) :
    h.permit x y := by
  have d := e.same hx hy
  cases v : h.b <;> simp [permit,direct,v,d] <;> exact fun a b => (b a).elim

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
theorem mask_outside (early : ∀ h ∈ l, g.Before h) {i j : I}
    (hx : u i ∈ g.H) (hy : v j ∈ g.H) : mask l u v M i j = M i j := by
  classical
  exact ite_eq_left (fun h m => (early _ m).internal hx hy)

end Gate
end UMP.Shell.Contact
