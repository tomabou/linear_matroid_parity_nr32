import UMP.HIRoundStamp

/-! # Round-indexed invariants with guarded state transitions -/

namespace UMP.HI

variable {S V : Type} {m : Model S V} {s t : S} {P R Q : S → Prop} {k h i j : ℕ}

theorem Ensures.carry {z : Result S V} {H : S → ℕ → V → V → Prop} (a : Ensures P H z)
    (b : ∀ t, z = .done t → Q t) : Ensures (fun t => P t ∧ Q t) H z := by
  cases z with
  | done t => exact ⟨a,b t rfl⟩
  | hit => exact a

namespace Model

def Preserve (m : Model S V) (P : S → Prop) (k : ℕ) (Q : S → Prop) :=
  ∀ ⦃s t⦄, m.Mutation P s k t → Q s → Q t

theorem Preserve.grow (pr : m.Preserve P k Q) (a : m.Growing P k i j s)
    (hi : i < m.width) (hj : j < m.inputs) (q : Q s) (t : S)
    (e : m.growOne k i j s = .done t) : Q t := by
  unfold growOne at e
  split at e
  · next u v hu hv =>
      split at e
      · next edge =>
          obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp edge
          cases e
          exact pr (.grow a hi hj hu hv x y) q
      · cases e; exact q
  · cases e; exact q

theorem Preserve.shrink (pr : m.Preserve P k Q) (a : m.Inspecting P k h i j s)
    (hk : k < h) (hh : h ≤ 2*k+1) (hi : i < m.width) (hj : j < m.width)
    (q : Q s) (t : S) (e : m.inspectOne k h i j s = .done t) : Q t := by
  unfold inspectOne at e
  split at e
  · next u v hu hv =>
      split at e
      · next edge =>
          obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp edge
          split at e
          · next same =>
              cases e
              exact pr (.blossom a hk hh hi hj hu hv x y same) q
          · cases e
      · cases e; exact q
  · cases e; exact q

theorem Preserve.lower (pr : m.Preserve P k Q) (law : m.Law P)
    (r : m.Ready P k s) (q : Q s) :
    Ensures (fun t => m.Grown P k t ∧ Q t) (m.Hit P) (m.lower k s) := by
  apply Ensures.map (Q := fun t => m.Growing P k m.width 0 t ∧ Q t) _
    (fun _ h => ⟨h.1.finish,h.2⟩)
  refine sweep_spec (fun i t => m.Growing P k i 0 t ∧ Q t) _ s ⟨r.start,q⟩ ?_
  intro i hi t ht
  apply Ensures.map (Q := fun u => m.Growing P k i m.inputs u ∧ Q u) _
    (fun _ h => ⟨h.1.endRow,h.2⟩)
  exact sweep_spec (fun j u => m.Growing P k i j u ∧ Q u) _ t ht
    (fun _ hj _ g => (law.growOne_spec g.1 hi hj).carry (pr.grow g.1 hi hj g.2))

theorem Preserve.bucket (pr : m.Preserve P k Q) (law : m.Law P)
    (r : m.Inspecting P k h 0 0 s) (q : Q s) (lo : k < h) (hh : h ≤ 2*k+1) :
    Ensures (fun t => m.Inspecting P k (h+1) 0 0 t ∧ Q t) (m.Hit P)
      (m.upperBucket k h s) := by
  apply Ensures.map (Q := fun u => m.Inspecting P k h m.width 0 u ∧ Q u) _
    (fun _ h => ⟨h.1.endBucket,h.2⟩)
  refine sweep_spec (fun i t => m.Inspecting P k h i 0 t ∧ Q t) _ s ⟨r,q⟩ ?_
  intro i hi t ht
  apply Ensures.map (Q := fun u => m.Inspecting P k h i m.width u ∧ Q u) _
    (fun _ h => ⟨h.1.endRow,h.2⟩)
  exact sweep_spec (fun j u => m.Inspecting P k h i j u ∧ Q u) _ t ht
    (fun _ hj _ a => (law.inspectOne_spec a.1 lo hh hi hj).carry (pr.shrink a.1 lo hh hi hj a.2))

theorem Preserve.upper (pr : m.Preserve P k Q) (law : m.Law P)
    (r : m.Grown P k s) (q : Q s) :
    Ensures (fun t => m.Ready P (k+1) t ∧ Q t) (m.Hit P) (m.upper k s) := by
  apply Ensures.map (Q := fun u => m.Inspecting P k (k+1+(k+1)) 0 0 u ∧ Q u) _
    (fun _ h => ⟨h.1.finish,h.2⟩)
  refine sweep_spec (fun a t => m.Inspecting P k (k+1+a) 0 0 t ∧ Q t) _ s ⟨r.start,q⟩ ?_
  intro a ha t ht
  exact pr.bucket (h := k+1+a) law ht.1 ht.2 (by omega) (by omega)

theorem Law.indexed (law : m.Law P) (ok : P s) (f : m.Fits s)
    {I : ℕ → S → Prop} (init : I 0 s) (advance : ∀ k t, I k t → I (k+1) t)
    (safe : ∀ k, m.Preserve P k (I k)) (k : ℕ) :
    Ensures (fun t => m.Ready P k t ∧ I k t) (m.Hit P) (m.rounds k s) := by
  refine sweep_spec (fun j t => m.Ready P j t ∧ I j t) _ s ⟨initial ok f,init⟩ ?_
  intro j _ t ht
  apply ((safe j).lower law ht.1 ht.2).next
  intro u hu
  exact ((safe j).upper law hu.1 hu.2).map (fun _ h => ⟨h.1,advance _ _ h.2⟩)

end Model
end UMP.HI
