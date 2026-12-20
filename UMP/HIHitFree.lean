import UMP.HIHitRoots

/-! # Two rectangular tests exactly characterize independence at any hit -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

open Peel

omit [DecidableEq F] in
theorem extra_rows {V I : Type} [DecidableEq I] [DecidableEq V] [Fintype V]
    {B : V → V → F} {R C : Finset V} {Z : Finset I} {u : I → V}
    (inj : Function.Injective u) (apart : Disjoint R (Z.image u))
    {d : ℕ} (size : R.card + d = C.card) :
    (∃ D ⊆ Z, D.card = d ∧ Free B (R ∪ D.image u) C) ↔
      Free (fun x y => B y x) C R ∧ Free B (R ∪ Z.image u) C := by
  rw [← extend_rows subset_union_left]
  have count (D : Finset I) (sub : D ⊆ Z) :
      #(R ∪ D.image u) = R.card + D.card := by
    rw [card_union_of_disjoint (apart.mono_right (image_mono u sub)),card_image_of_injective _ inj]
  constructor
  · rintro ⟨D,sub,two,h⟩
    exact ⟨_,subset_union_left,Finset.union_subset_union (Subset.refl R) (image_mono u sub),
      by rw [count D sub,two,size],h⟩
  · rintro ⟨E,left,right,sz,h⟩
    let D := Z.filter (fun i => u i ∈ E)
    have sub : D ⊆ Z := filter_subset _ _
    have eq : R ∪ D.image u = E := by
      apply Subset.antisymm
      · apply union_subset left
        intro v hv
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
        exact (mem_filter.mp hi).2
      · intro v hv
        rcases mem_union.mp (right hv) with mem|mem
        · exact mem_union_left _ mem
        · obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
          exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hi,hv⟩))
    rw [← eq,count D sub] at sz
    exact ⟨D,sub,by omega,eq.symm ▸ h⟩

omit [DecidableEq F] in
theorem two_rows {V I : Type} [DecidableEq I] [DecidableEq V] [Fintype V]
    {B : V → V → F} {R C : Finset V} {Z : Finset I} {u : I → V}
    (inj : Function.Injective u) (apart : Disjoint R (Z.image u))
    (size : R.card + 2 = C.card) :
    (∃ D ⊆ Z, D.card = 2 ∧ Free B (R ∪ D.image u) C) ↔
      Free (fun x y => B y x) C R ∧ Free B (R ∪ Z.image u) C := by
  exact extra_rows inj apart size

theorem hit_free (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let v := project s t x y
    let R := required t s v
    let C := incoming t s v
    Independent A v ↔ Free (fun x y => t.A y x) C R ∧
      Free t.A (R ∪ (liveRoots t).image (unitRow n N)) C := by
  obtain ⟨_,log⟩ := hit_log hs bound hit
  obtain ⟨sub,two⟩ := hit_spent hs bound hit
  have h := (hit_choice hs bound hit sub two).1
  dsimp only
  rw [hit_roots hs bound hit]
  exact (hit_complete_iff hs bound hit).trans (two_rows unitRow_inj log.band_disjoint h)

def serial : Vertex n r (N+1) → ℕ
  | .inl (i,b) => 2*i.val + b.toNat
  | .inr (.inl i) => 2*n + i.val
  | .inr (.inr (i,b)) => 2*n + r + 2*i.val + b.toNat

theorem serial_inj : Function.Injective (serial (n := n) (r := r) (N := N)) := by
  rintro (⟨i,b⟩|i|⟨i,b⟩) (⟨l,d⟩|l|⟨l,d⟩) e <;>
    (try cases b) <;> (try cases d) <;> simp [serial] at e ⊢ <;> omega

end UMP.HI.Reverse
