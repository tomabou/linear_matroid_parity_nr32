import UMP.HICutContractMask

/-! # Nested contractions in arbitrary orientations with a single initial mask -/

namespace UMP.Shell.Contact.Gate
open Finset Matrix
variable {I F V : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq V]
  {M : Matrix I I F} {u v : I → V} {g h : Gate V} {l : List (Gate V)}

def viewed (h : Gate V) (b : Bool) (x y : V) :=
  if b then h.direct x y else h.direct y x

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
theorem view_iff (b : Bool) : h.Respects u v M ↔
    ∀ i j, face b M i j ≠ 0 → h.viewed b (axis b u v i) (axis b v u j) := by
  cases b
  · exact ⟨fun H i j => H j i,fun H i j => H j i⟩
  · rfl

omit [DecidableEq V] in
theorem Before.pad (e : g.Before h) (b : Bool) {x y : V} (hx : x ∈ g.H)
    (hy : y ∈ g.H) : h.viewed b x y := by
  cases b
  · exact (e.internal hy hx).1
  · exact (e.internal hx hy).1

omit [DecidableEq V] in
theorem Before.move (e : g.Before h) (b : Bool) {x z : V} (hx : x ∈ g.H)
    (hz : z ∈ g.H) (y : V) : h.viewed b x y → h.viewed b z y := by
  simp [viewed,direct,e.same hx hz]

omit [DecidableEq I] in
theorem Respects.clean (e : g.Respects u v M) :
    ∀ i j, face g.b M i j ≠ 0 → j ∈ g.row v u → i ∈ g.row u v := by
  intro i j nz
  have a := (view_iff g.b).mp e i j nz
  cases b : g.b <;> simpa [viewed,direct,b,row,axis,slots] using a

/-- The layout depends on the geometry alone. It is not a matching oracle. -/
noncomputable def peel (g : Gate V) (u v : I → V) (M : Matrix I I F) : Matrix I I F := by
  classical
  exact if e : g.Balanced u v then
    let σ := Classical.choose (padding_exists e)
    let q := Classical.choose (Classical.choose_spec (padding_exists e))
    face g.b (collapse (face g.b M) (g.row u v) (g.row v u) (g.row u v) σ (σ q))
  else 0

theorem peel_layout (e : g.Balanced u v) :
    ∃ (σ : Equiv.Perm I) (q : I),
      Through (g.row u v) (g.row v u) (g.row u v) σ q ∧
      ∀ M : Matrix I I F, face g.b (g.peel u v M) =
        collapse (face g.b M) (g.row u v) (g.row v u) (g.row u v) σ (σ q) := by
  classical
  refine ⟨_,_,Classical.choose_spec (Classical.choose_spec (padding_exists e)),fun M => ?_⟩
  have double : ∀ N : Matrix I I F, face g.b (face g.b N) = N := by
    intro N
    cases b : g.b <;> simp [face]
  simp only [peel,dite_eq_left e,double]

theorem peel_det (e : g.Balanced u v) (d : g.Respects u v M) :
    (g.peel u v M).det = M.det := by
  obtain ⟨σ,q,through,eq⟩ := peel_layout (F := F) e
  rw [← face_det g.b,eq,← collapse_directed through d.clean,face_det]

theorem peel_respects (e : g.Balanced u v) (z : g.Before h) (d : h.Respects u v M) :
    h.Respects u v (g.peel u v M) := by
  obtain ⟨σ,q,through,eq⟩ := peel_layout (F := F) e
  rw [view_iff g.b,eq]
  apply collapse_preserves through
  · intro i ri j cj
    exact z.pad _ (mem_filter.mp ri).2 (mem_filter.mp cj).2
  · intro i ri j
    exact z.move _ (mem_filter.mp ri).2 (mem_filter.mp through.1).2 _
  exact (view_iff _).mp d

noncomputable def sweep (l : List (Gate V)) (u v : I → V) (M : Matrix I I F) :=
  l.foldl (fun N g => g.peel u v N) M

theorem sweep_det (order : l.Pairwise Before) (bal : ∀ g ∈ l, Balanced g u v)
    (d : ∀ g ∈ l, Respects g u v M) : (sweep l u v M).det = M.det := by
  induction l generalizing M with
  | nil => rfl
  | cons g l ih =>
    obtain ⟨front,rest⟩ := List.pairwise_cons.mp order
    have e := bal g List.mem_cons_self
    change (sweep l u v (g.peel u v M)).det = _
    rw [ih rest (fun h m => bal _ (List.mem_cons_of_mem _ m))
      (fun h m => peel_respects e (front h m) (d _ (List.mem_cons_of_mem _ m)))]
    exact peel_det e (d _ List.mem_cons_self)

/-- A dimension error at any oriented cut rules out every term in the original minor.
The outer dimension of the minor itself is dealt with separately. -/
noncomputable def contract (l : List (Gate V)) (u v : I → V) (M : Matrix I I F) : F := by
  classical
  exact if ∀ g ∈ l, Balanced g u v then (sweep l u v (mask l u v M)).det else 0

/-- Signed nested identity, including empty lists, singular inputs and mixed orientations.
Validity is only assumed on the input, never on any intermediate matrix. -/
theorem contract_eq (order : l.Pairwise Before) (a : ∀ g ∈ l, Valid g u v M) :
    contract l u v M = M.det := by
  classical
  unfold contract
  split
  · rename_i e
    rw [sweep_det order e (fun _ m => mask_respects m),mask_det a]
  rename_i bad
  push Not at bad
  obtain ⟨g,m,e⟩ := bad
  exact ((a g m).singular e).symm

end UMP.Shell.Contact.Gate
