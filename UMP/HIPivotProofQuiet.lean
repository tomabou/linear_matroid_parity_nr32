import UMP.HIPivotProofHull

/-! # Restriction of a partially normalized chart to its untouched coordinates -/

namespace UMP.HI.Peel
open Finset
variable {V F : Type} [Field F] {A B : V → V → F} {R C : Finset V}

theorem free_congr (e : ∀ x ∈ R, ∀ y ∈ C, A x y = B x y) :
    Free A R C ↔ Free B R C := by
  have sum (f : V → F) (x) (m : x ∈ R) :
      ∑ y ∈ C, f y * A x y = ∑ y ∈ C, f y * B x y :=
    sum_congr rfl fun y n => by rw [e x m y n]
  exact ⟨fun h f eq => h f fun x m => (sum f x m).trans (eq x m),
    fun h f eq => h f fun x m => (sum f x m).symm.trans (eq x m)⟩

end UMP.HI.Peel

namespace UMP.HI.Reverse
open Frozen Config Finset Peel
variable {V F : Type} [Field F] {A : V → V → F}
    {U : Finset V} {ps : List (Pivot V)} {p q : Pivot V}

private def Silent (A : V → V → F) (U : Finset V) (p : Pivot V) :=
  ∀ z ∈ U, if p.tipRow then A p.row z = 0 else A z p.col = 0

private theorem silent_transfer (avoid : q.Avoids A p) (quiet : Silent A U q) :
    Silent (p.eliminate A) U q := by
  intro z mz
  have e := quiet z mz
  cases h : q.tipRow <;> simp [Pivot.Avoids,h] at avoid e <;>
    simp [Pivot.eliminate,avoid,e]

private theorem silent_run (rev : Pivot.Reverse A ps)
    (h : ∀ p ∈ ps, Silent A U p) :
    ∀ i ∈ U, ∀ j ∈ U, Pivot.run A ps i j = A i j := by
  induction ps generalizing A with
  | nil => exact fun _ _ _ _ => rfl
  | cons p ps ih =>
    have quiet := h _ List.mem_cons_self
    have old (q) (m : q ∈ ps) :=
      silent_transfer (rev.2.1 q m) (h q (List.mem_cons_of_mem p m))
    intro i mi j mj
    rw [Pivot.run,ih (rev.2.2.transfer rev.2.1) old i mi j mj]
    cases e : p.tipRow
    · have a := quiet i mi
      simp [e] at a
      simp [Pivot.eliminate,a]
    · have a := quiet j mj
      simp [e] at a
      simp [Pivot.eliminate,a]

theorem quiet_run (rev : Pivot.Reverse A ps)
    (h : ∀ p ∈ ps, ∀ z ∈ U, ¬ Adj A (tip p) z) :
    ∀ i ∈ U, ∀ j ∈ U, Pivot.run A ps i j = A i j := by
  apply silent_run rev
  intro p m z mz
  have no := h p m z mz
  split
  · next b => exact of_not_not (fun n => no (.inl (by simpa [tip,b] using n)))
  · next b => exact of_not_not (fun n => no (.inr (by simpa [tip,b] using n)))

variable [DecidableEq V]

theorem Stable.unchanged (rev : Pivot.Reverse A ps) (h : Stable A ps U) :
    ∀ i ∈ U, ∀ j ∈ U,
      Pivot.run A (ps.filter fun p => decide (p.row ∉ U)) i j = A i j := by
  apply quiet_run (rev.filtered _)
  intro p mp z mz e
  obtain ⟨m,out⟩ := List.mem_filter.mp mp
  exact (of_decide_eq_true out) (h p m z mz e).1

theorem restrict_coordinate {R : Finset V} (f : Pivot V → V)
    (cover : ∀ z ∈ R, z ∈ U ∨ ∃ p ∈ ps, f p = z)
    (same : ∀ p ∈ ps, f p ∈ U ↔ p.row ∈ U) :
    R \ ((ps.filter fun p => decide (p.row ∉ U)).map f).toFinset = R ∩ U := by
  ext z
  rw [mem_sdiff,mem_inter,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,?_⟩
    rcases cover z m with a|⟨p,mp,rfl⟩
    · exact a
    · by_contra no
      exact h ⟨_,List.mem_filter.mpr ⟨mp,decide_eq_true (mt (same p mp).mpr no)⟩,rfl⟩
  · rintro ⟨m,h⟩
    refine ⟨m,?_⟩
    rintro ⟨p,mq,rfl⟩
    obtain ⟨mp,no⟩ := List.mem_filter.mp mq
    exact (of_decide_eq_true no) ((same p mp).mp h)

end UMP.HI.Reverse
