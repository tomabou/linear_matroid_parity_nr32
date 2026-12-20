import UMP.HIInputClosure

/-! # A contact at level sum 2j+1 certifies the absence of shorter gains -/

namespace UMP.HI
variable {S V : Type}

theorem sweep_tag {f : ℕ → S → Result S V} {k : ℕ}
    (step : ∀ i s, Ensures (fun _ => True) (fun _ j _ _ => j = k) (f i s))
    (n : ℕ) (s : S) : Ensures (fun _ => True) (fun _ j _ _ => j = k) (sweep f n s) :=
  sweep_spec (fun _ _ => True) n s trivial (fun i _ t _ => step i t)

theorem Model.round_tag (m : Model S V) (k : ℕ) (s : S) :
    Ensures (fun _ => True) (fun _ j _ _ => j = k) (m.round k s) := by
  unfold round
  apply Ensures.next (Q := fun _ => True)
  · apply sweep_tag
    intro i t
    apply sweep_tag
    intro j u
    unfold growOne
    split <;> first | exact trivial | split <;> exact trivial
  · intro t _
    apply sweep_tag
    intro h u
    apply sweep_tag
    intro i v
    apply sweep_tag
    intro j w
    unfold inspectOne
    split <;> first | exact trivial | split_ifs <;> first | exact trivial | rfl

theorem Model.hit_prefix (m : Model S V) {k j : ℕ} {s t : S} {x y : V}
    (hit : m.rounds k s = .hit t j x y) : j < k ∧ ∃ w, m.rounds j s = .done w := by
  induction k with
  | zero => simp [rounds,sweep] at hit
  | succ k ih =>
    change (m.rounds k s).next (m.round k) = _ at hit
    cases e : m.rounds k s with
    | done w =>
      rw [e,Result.next] at hit
      have tag := m.round_tag k w
      rw [hit] at tag
      have eq : j = k := tag
      subst j
      exact ⟨Nat.lt_succ_self _,w,e⟩
    | hit w i u v =>
      have old := ih (by rw [e,Result.next] at hit; exact e.trans hit)
      exact ⟨Nat.lt_succ_of_lt old.1,old.2⟩

namespace Reverse
open Dictionary Config Cover Layers
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_ready (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) : j < k ∧ Ready A j s := by
  let c := setup s (Blocks.active A s) N
  have prior := (metered_input hs bound k).1
  obtain ⟨lt,w,hw⟩ := c.model.hit_prefix (s := c.start (chartAt A s N)) (k := k) (prior.symm.trans hit)
  exact ⟨lt,(pause_input hs bound ((metered_input hs bound j).1.trans hw)).2.2.2.2⟩

theorem hit_shortest (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) {v : UMP.Selection n}
    (ok : UMP.Reserve.check A s j v = true) : Shortest A s v := by
  have ready := (hit_ready hs bound hit).2
  obtain ⟨size,rank⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨card,dist⟩ := of_decide_eq_true size
  exact ⟨⟨rankTest_iff.mp rank,card⟩,fun _ g => dist.le.trans (ready.2 _ g)⟩

end Reverse
end UMP.HI
