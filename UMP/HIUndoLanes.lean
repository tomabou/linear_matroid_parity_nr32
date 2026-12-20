import UMP.HIOnlineLanes

/-! # Scan domains for arbitrary reverse elimination orders

Eliminating a pivot cannot create a nonzero row or column out of
a zero one. The row and column can have different source entries.
Tracing each support coordinate back through the logged insertions
finds an original slot, a bud retained in the lane, or a recorded tip.
-/
namespace UMP.HI.Reverse.Heads
open Dictionary Augment Cover Config Recorder Frozen
variable {V F : Type} [Field F]

/-- This also covers singular elimination data and repeated pivots. -/
theorem undo_sources (B : V → V → F) (ps : List (Pivot V)) (x y : V)
    (nz : Pivot.run B ps x y ≠ 0) :
    (∃ z, B x z ≠ 0) ∧ ∃ z, B z y ≠ 0 := by
  induction ps generalizing B with
  | nil => exact ⟨⟨y,nz⟩,⟨x,nz⟩⟩
  | cons p ps ih =>
    obtain ⟨⟨u,hx⟩,⟨v,hy⟩⟩ := ih (p.eliminate B) nz
    constructor
    · by_contra no
      push Not at no
      exact hx (by simp [Pivot.eliminate,no])
    · by_contra no
      push Not at no
      exact hy (by simp [Pivot.eliminate,no])

theorem source_or_inserted [DecidableEq V] {O : Set V} {B D : V → V → F}
    {ps : List (Pivot V)} (chain : Chain O B D ps) (x : V) (live : Live D x) :
    Live B x ∨ (∃ p ∈ ps, x = bud p) ∨ ∃ p ∈ ps, x = tip p := by
  induction chain with
  | start => exact .inl live
  | @add C qs base d prior valid _ ih =>
    by_cases b : x = d.bud
    · exact .inr (.inl ⟨d.pivot,List.mem_cons_self,b.trans (bud_pivot d).symm⟩)
    by_cases t : x = d.tip
    · exact .inr (.inr ⟨d.pivot,List.mem_cons_self,t.trans (tip_pivot d).symm⟩)
    have old : Live C x := by
      by_contra no
      obtain ⟨y,edge⟩ := live
      have eq : ∀ z, Adj C x z → d.inside x = d.inside z :=
        fun z e => (no ⟨z,e⟩).elim
      exact no ⟨y,(valid.unchanged ⟨b,t⟩ eq).mp edge⟩
    rcases ih old with arm|⟨p,m,e⟩|⟨p,m,e⟩
    · exact .inl arm
    · exact .inr (.inl ⟨p,List.mem_cons_of_mem _ m,e⟩)
    · exact .inr (.inr ⟨p,List.mem_cons_of_mem _ m,e⟩)

variable [DecidableEq F] {n r N k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)}
    {T : Stored.Packed F s Z} {t : State (Vertex n r (N+1)) F}
    {ds : List (Step2 (Vertex n r (N+1)))}

theorem undo_lanes (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (stop : (scheduleLog T N k).1.state = (t,ds))
    (ps : List (Pivot (Vertex n r (N+1)))) (x y : Vertex n r (N+1))
    (nz : Pivot.run t.A ps x y ≠ 0) :
    (x ∈ (lanes (setup s Z N) ds).1 ∨ ∃ p ∈ ds.map Step2.pivot, x = tip p) ∧
    (y ∈ (lanes (setup s Z N) ds).2 ∨ ∃ p ∈ ds.map Step2.pivot, y = tip p) := by
  let c := setup s Z N
  obtain ⟨_,_,sp,_,lg⟩ := scheduleLog_terminal h good bound stop
  have bi : Bipartite c.base t.A := by
    have num : replaySteps (padded h (N+1)) ds = t.A := sp.numeric
    rw [← num]
    cases ds with
    | nil => exact bipartite_padded h
    | cons d prev =>
      have v := (scheduleLog_two h good bound k [] d prev (by rw [stop]; rfl)).1
      rw [good,fill_eq] at v
      exact v.preserved
  have classify (z : Vertex n r (N+1)) (b : Bool) (side : c.base z = b) (live : Live t.A z) :
      z ∈ (if b then (lanes c ds).1 else (lanes c ds).2) ∨
        ∃ p ∈ ds.map Step2.pivot, z = tip p := by
    rcases source_or_inserted lg.chain z live with old|buds|tips
    · refine .inl (mem_lanes c ds (fun _ _ => rfl) sp.order z b side ?_)
      obtain ⟨w,e⟩ := old
      apply (mem_retain _ _ _).mpr
      exact .inl (List.mem_toFinset.mpr (List.mem_append.mpr (support_padded h z w e)))
    · refine .inl (mem_lanes c ds (fun _ _ => rfl) sp.order z b side ?_)
      obtain ⟨p,mem,eq⟩ := buds
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
      exact (mem_retain _ _ _).mpr (.inr ⟨d,hd,(bud_pivot d).symm.trans eq.symm⟩)
    · exact .inr tips
  obtain ⟨⟨u,hx⟩,⟨v,hy⟩⟩ := undo_sources t.A ps x y nz
  exact ⟨classify x true (bi _ _ hx).1 ⟨u,.inl hx⟩,
    classify y false (bi _ _ hy).2 ⟨v,.inr hy⟩⟩

end UMP.HI.Reverse.Heads
