import UMP.ShellLiveTransfer

/-! # Stable row indexing for summaries and inactive-to-active tests -/

namespace UMP.Shell.Phase

open UMP.Connect UMP.Connect.Tower UMP.Restore
variable {K E X I R V U : Type} [Field K] [AddCommGroup X] [Module K X] [DecidableEq E]

open UMP.Shell.Bridge
variable {C : Type} {L : Layer K E X I C} {z y : Frame E X I C R}

variable [Fintype R] [DecidableEq K] (L : Layer K E X I C) (z : Frame E X I C R)
    (G : C → C → Prop)

omit [DecidableEq E] in
theorem safe_active (b : I → Prop) :
    Safe G (Beta.restrict (L.transfer z) Prod.fst (L.incoming z)) (fun r => b r.val.1) ↔
    Safe G (L.activeRows z) (fun r => b r.1) := by
  constructor
  · intro h r s i j e m
    by_cases hr : Beta.Live (L.incoming z) r.1
    · by_cases hs : Beta.Live (L.incoming z) s.1
      · rw [active_row L z r hr,active_row L z s hs] at m
        exact h ⟨r,hr⟩ ⟨s,hs⟩ i j e m
      · simp [minor,dead_row L z s hs] at m
    · simp [minor,dead_row L z r hr] at m
  · intro h r s i j e m
    apply h r.val s.val i j e
    rw [active_row L z _ r.property,active_row L z _ s.property]
    exact m

omit [DecidableEq E] in
theorem hit_active (u : C → K) :
    Hit G (Beta.restrict (L.transfer z) Prod.fst (L.incoming z)) u ↔
    Hit G (L.activeRows z) u := by
  constructor
  · rintro ⟨r,i,j,e,m⟩
    exact ⟨r.val,i,j,e,by rw [active_row L z _ r.property]; exact m⟩
  · rintro ⟨r,i,j,e,m⟩
    by_cases hr : Beta.Live (L.incoming z) r.1
    · rw [active_row L z _ hr] at m
      exact ⟨⟨r,hr⟩,i,j,e,m⟩
    · simp [minor,dead_row L z r hr] at m

variable [Fintype I] {J : Type}

omit [DecidableEq E] in
theorem padded_summary (D : I → I → Prop)
    (sym : ∀ i j, D i j → D j i) (se : ∀ i j, G i j → G j i)
    (p : Components G (L.activeRows z) J) (v : I → K) :
    Beta.Vanishes (Beta.Plus D G (L.transfer z) Prod.fst) (L.incoming z) v ↔
      Beta.Summary (L.incoming z) v (fun b => Beta.Keeps D (L.incoming z) b ∧
        ∀ c, HubSafe (p.block c) (fun r => b r.1))
        (fun i => Beta.Flag D (L.incoming z) i ∨ ∃ r, r.1 = i ∧ p.flag (L.transfer z r)) := by
  let := LinearOrder.lift' (Fintype.equivFin (I × R)) (Fintype.equivFin (I × R)).injective
  rw [Beta.summarize (Beta.plus_symm sym)]
  have he : Beta.Keeps (Beta.Plus D G (L.transfer z) Prod.fst) (L.incoming z) =
      (fun b => Beta.Keeps D (L.incoming z) b ∧ ∀ c,
        HubSafe (p.block c) (fun r => b r.1)) := by
    funext b
    exact propext ((Beta.plus_keeps b).trans
      (and_congr_right' ((safe_active L z G b).trans (Bridge.active_exact p _))))
  have hf : Beta.Flag (Beta.Plus D G (L.transfer z) Prod.fst) (L.incoming z) =
      (fun i => Beta.Flag D (L.incoming z) i ∨ ∃ r, r.1 = i ∧ p.flag (L.transfer z r)) := by
    funext i
    apply propext
    rw [Beta.plus_flag]
    exact or_congr Iff.rfl (exists_congr (fun r =>
      and_congr_right' ((hit_active L z G _).trans (Bridge.inactive_exact p se _))))
  rw [he,hf]

end UMP.Shell.Phase
