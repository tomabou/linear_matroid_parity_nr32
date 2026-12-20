import UMP.HIRoundMove

/-! # Individual cursor advances while the table is changing -/

namespace UMP.HI.Model

variable {S V : Type} {m : Model S V} {P : S → Prop} {s t : S} {k h i j : ℕ}

/-- Previously seen input positions remain clear. Newly generated contacts
to unseen lines come from a later bucket. -/
theorem Discovery.advance (d : m.Discovery s t k i j)
    (g : m.Growing P k i j s) (p : P t) (ft : m.Fits t) : m.Growing P k i (j+1) t := by
  refine ⟨p, ft, ?_, ?_⟩
  · intro x a y b e
    rcases d.edge _ _ _ _ e with old | born
    · exact g.edge _ _ _ _ old
    · omega
  · intro x a b e
    rcases d.free _ _ _ e with old | born
    · have hi := g.free _ _ _ old
      by_cases eq : x = k ∧ a = i ∧ b = j
      · rcases eq with ⟨rfl,rfl,rfl⟩
        exact (d.removed e).elim
      · omega
    · omega

theorem Merger.advance (d : m.Merger s t k h i j)
    (g : m.Inspecting P k h i j s) (hh : h ≤ 2*k+1) (p : P t) (ft : m.Fits t) :
    m.Inspecting P k h i (j+1) t := by
  refine ⟨⟨p,ft,?_,?_⟩,?_⟩
  · intro x a y b e
    have hxy := e.1
    rcases d.edge _ _ _ _ e with old | ⟨c,ht,hc,_⟩ | high
    · exact g.edge _ _ _ _ old
    · omega
    · omega
  · intro x a b e
    rcases d.free _ _ _ e with old | born
    · exact g.free _ _ _ old
    · exact born
  · intro x a y b e eq
    have hxy := e.1
    rcases d.edge _ _ _ _ e with old | ⟨c,ht,hc,hq,slot⟩ | high
    · have hi := g.cursor _ _ _ _ old eq
      by_cases he : x = h ∧ a = i ∧ y = 2*k+1-h ∧ b = j
      · rcases he with ⟨rfl,rfl,rfl,rfl⟩
        exact (d.removed e).elim
      · omega
    · omega
    · omega

theorem growOne_miss (hn : ¬ m.Free s k i j) : m.growOne k i j s = .done s := by
  unfold growOne
  cases hv : m.vl s k i with
  | none => rfl
  | some u =>
    cases h : m.input j with
    | none => rfl
    | some v =>
      dsimp only
      rw [ite_eq_right]
      intro e
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp e
      exact hn ⟨u,v,hv,h,ha,hb⟩

theorem inspectOne_miss (hk : k < h) (hn : ¬m.Edge s h i (2*k+1-h) j) :
    m.inspectOne k h i j s = .done s := by
  unfold inspectOne
  cases hv : m.vl s h i with
  | none => rfl
  | some u =>
    cases hq : m.vl s (2*k+1-h) j with
    | none => rfl
    | some v =>
      dsimp only
      rw [ite_eq_right]
      intro e
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp e
      exact hn ⟨by omega,u,v,hv,hq,ha,hb⟩

theorem Law.growOne_spec (law : m.Law P) (g : m.Growing P k i j s)
    (hi : i < m.width) (hj : j < m.inputs) :
    Ensures (m.Growing P k i (j+1)) (m.Hit P) (m.growOne k i j s) := by
  by_cases live : m.Free s k i j
  · obtain ⟨u,v,hu,hv,he,ha⟩ := live
    obtain ⟨p,ft,d⟩ := law.grow g hi hj hu hv he ha
    simp only [growOne,hu,hv,he,ha,Bool.and_self,ite_true]
    exact d.advance g p ft
  · rw [growOne_miss live]
    have d : m.Discovery s s k i j := ⟨live,fun _ _ _ h => Or.inl h,fun _ _ _ _ h => Or.inl h⟩
    exact d.advance g g.good g.fits

theorem Law.inspectOne_spec (law : m.Law P) (g : m.Inspecting P k h i j s)
    (hk : k < h) (hh : h ≤ 2*k+1) (hi : i < m.width) (hj : j < m.width) :
    Ensures (m.Inspecting P k h i (j+1)) (m.Hit P) (m.inspectOne k h i j s) := by
  by_cases live : m.Edge s h i (2*k+1-h) j
  · obtain ⟨_,u,v,hu,hv,he,ha⟩ := live
    cases same : m.sameRoot s u v with
    | true =>
      obtain ⟨p,ft,d⟩ := law.shrink g hk hh hi hj hu hv he ha same
      simp only [inspectOne,hu,hv,he,ha,same,Bool.and_self,ite_true]
      exact d.advance g hh p ft
    | false =>
      simp only [inspectOne,hu,hv,he,ha,same,Bool.and_self,ite_true,Bool.false_eq_true,ite_false]
      refine ⟨g.good,g.fits,he,ha,same,h,i,2*k+1-h,j,hu,hv,hi,hj,by omega,hk,by omega,?_⟩
      intro x a y b e
      have := g.edge _ _ _ _ e
      omega
  · rw [inspectOne_miss hk live]
    have d : m.Merger s s k h i j := ⟨live,fun _ _ _ h => Or.inl h,fun _ _ _ _ h => Or.inl h⟩
    exact d.advance g hh g.good g.fits

end UMP.HI.Model
