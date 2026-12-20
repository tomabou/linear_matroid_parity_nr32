import UMP.HIRoundInvariant

/-!
# Carry round-indexed invariants through an early return

The lower scan cannot return a contact. The upper scan returns the very
state it inspected, so the invariant is available at the contact round
without rewinding to an earlier state or replaying any pivot.
-/

namespace UMP.HI

variable {S V : Type} {m : Model S V} {s t : S} {P Q : S → Prop} {k h j : ℕ}

theorem sweep_done_of_all {f : ℕ → S → Result S V}
    (all : ∀ i z, ∃ w, f i z = .done w) (n : ℕ) (s : S) :
    ∃ w, sweep f n s = .done w := by
  induction n with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨t,e⟩ := ih
    rw [sweep,e,Result.next]
    exact all n t

namespace Model

theorem lower_done (m : Model S V) (k : ℕ) (s : S) : ∃ w, m.lower k s = .done w := by
  apply sweep_done_of_all
  intro i t
  apply sweep_done_of_all
  intro j u
  unfold growOne
  split
  · split <;> exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

/-- The upper cursor at the actual returned slots. -/
def ContactCursor (m : Model S V) (t : S) (k : ℕ) (x y : V) : Prop :=
  ∃ h i j, k < h ∧ h ≤ 2*k+1 ∧ m.vl t h i = some x ∧ m.vl t (2*k+1-h) j = some y ∧
    m.UpperCursor t k h i j

theorem Preserve.hitBucket (pr : m.Preserve P k Q) (law : m.Law P)
    (r : m.Inspecting P k h 0 0 s) (q : Q s) (lo : k < h) (hh : h ≤ 2*k+1) :
    Ensures (fun t => m.Inspecting P k (h+1) 0 0 t ∧ Q t)
      (fun t j x y => j = k ∧ m.Grown P k t ∧ Q t ∧ m.ContactCursor t k x y)
      (m.upperBucket k h s) := by
  apply Ensures.map (Q := fun u => m.Inspecting P k h m.width 0 u ∧ Q u) _
    (fun _ h => ⟨h.1.endBucket,h.2⟩)
  refine sweep_spec (fun i t => m.Inspecting P k h i 0 t ∧ Q t) _ s ⟨r,q⟩ ?_
  intro i hi t ht
  apply Ensures.map (Q := fun u => m.Inspecting P k h i m.width u ∧ Q u) _
    (fun _ h => ⟨h.1.endRow,h.2⟩)
  refine sweep_spec (fun j u => m.Inspecting P k h i j u ∧ Q u) _ t ht ?_
  intro j hj u a
  have rj := (law.inspectOne_spec a.1 lo hh hi hj).carry (pr.shrink a.1 lo hh hi hj a.2)
  cases e : m.inspectOne k h i j u with
  | done v => rw [e] at rj; exact rj
  | hit v b x y =>
    unfold inspectOne at e
    split at e
    · next p q up low =>
        split at e
        · split at e
          · cases e
          · cases e
            exact ⟨rfl,a.1.toGrown,a.2,h,i,j,lo,hh,up,low,a.1.cursor⟩
        · cases e
    · cases e

theorem Preserve.hitUpper (pr : m.Preserve P k Q) (law : m.Law P)
    (r : m.Grown P k s) (q : Q s) :
    Ensures (fun t => m.Ready P (k+1) t ∧ Q t)
      (fun t j x y => j = k ∧ m.Grown P k t ∧ Q t ∧ m.ContactCursor t k x y) (m.upper k s) := by
  apply Ensures.map (Q := fun u => m.Inspecting P k (k+1+(k+1)) 0 0 u ∧ Q u) _
    (fun _ h => ⟨h.1.finish,h.2⟩)
  refine sweep_spec (fun a t => m.Inspecting P k (k+1+a) 0 0 t ∧ Q t) _ s ⟨r.start,q⟩ ?_
  intro a ha t ht
  exact pr.hitBucket (h := k+1+a) law ht.1 ht.2 (by omega) (by omega)

theorem Law.hitIndexed (law : m.Law P) (ok : P s) (f : m.Fits s)
    {I : ℕ → S → Prop} (init : I 0 s) (advance : ∀ k t, I k t → I (k+1) t)
    (safe : ∀ k, m.Preserve P k (I k)) {x y : V} (hit : m.rounds k s = .hit t j x y) :
    m.Grown P j t ∧ I j t ∧ m.ContactCursor t j x y := by
  induction k with
  | zero => simp [rounds,sweep] at hit
  | succ k ih =>
    change (m.rounds k s).next (m.round k) = _ at hit
    cases e : m.rounds k s with
    | hit w b u v =>
      rw [e,Result.next] at hit
      exact ih (e.trans hit)
    | done w =>
      rw [e,Result.next,round] at hit
      have hw := law.indexed ok f init advance safe k
      rw [e] at hw
      change m.Ready P k w ∧ I k w at hw
      obtain ⟨v,hv⟩ := m.lower_done k w
      rw [hv,Result.next] at hit
      have hr := (safe k).lower law hw.1 hw.2
      rw [hv] at hr
      change m.Grown P k v ∧ I k v at hr
      have a := (safe k).hitUpper law hr.1 hr.2
      rw [hit] at a
      change j = k ∧ m.Grown P k t ∧ I k t ∧ m.ContactCursor t k x y at a
      obtain ⟨rfl,g,b⟩ := a
      exact ⟨g,b⟩

end Model
end UMP.HI
