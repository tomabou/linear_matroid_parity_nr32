import UMP.HIRoundCursor

/-! # Complete lower and upper scans in a dynamically changing table -/

namespace UMP.HI.Model

variable {S V : Type} {m : Model S V} {P : S → Prop} {s : S} {k h i : ℕ}

theorem Ready.start (r : m.Ready P k s) : m.Growing P k 0 0 s := by
  refine ⟨r.good,r.fits,r.edge,?_⟩
  intro p a b e
  have := r.free _ _ _ e
  omega

theorem Growing.endRow (r : m.Growing P k i m.inputs s) :
    m.Growing P k (i+1) 0 s := by
  refine ⟨r.good,r.fits,r.edge,?_⟩
  intro p a b e
  have := r.free _ _ _ e
  have := r.fits.free _ _ _ e
  omega

theorem Growing.finish (r : m.Growing P k m.width 0 s) : m.Grown P k s := by
  refine ⟨r.good,r.fits,r.edge,?_⟩
  intro p a b e
  have := r.free _ _ _ e
  have := r.fits.free _ _ _ e
  omega

theorem Law.lower_spec (law : m.Law P) (r : m.Ready P k s) :
    Ensures (m.Grown P k) (m.Hit P) (m.lower k s) := by
  apply Ensures.map (Q := m.Growing P k m.width 0) _ (fun _ h => h.finish)
  refine sweep_spec (fun i => m.Growing P k i 0) _ s r.start ?_
  intro i hi t ht
  apply Ensures.map (Q := m.Growing P k i m.inputs) _ (fun _ h => h.endRow)
  exact sweep_spec (m.Growing P k i) _ t ht (fun _ hj _ g => law.growOne_spec g hi hj)

theorem Grown.start (r : m.Grown P k s) : m.Inspecting P k (k+1) 0 0 s := by
  refine ⟨r,?_⟩
  intro p a q b e eq
  have := e.1
  omega

theorem Inspecting.endRow (r : m.Inspecting P k h i m.width s) :
    m.Inspecting P k h (i+1) 0 s := by
  refine ⟨r.toGrown,?_⟩
  intro p a q b e eq
  have := r.cursor _ _ _ _ e eq
  have := r.fits.edge _ _ _ _ e
  omega

theorem Inspecting.endBucket (r : m.Inspecting P k h m.width 0 s) :
    m.Inspecting P k (h+1) 0 0 s := by
  refine ⟨r.toGrown,?_⟩
  intro p a q b e eq
  have := r.cursor _ _ _ _ e eq
  have := r.fits.edge _ _ _ _ e
  omega

theorem Inspecting.finish (r : m.Inspecting P k (k+1+(k+1)) 0 0 s) :
    m.Ready P (k+1) s := by
  refine ⟨r.good,r.fits,?_,r.free⟩
  intro p a q b e
  have h1 := r.edge _ _ _ _ e
  have odd := (r.fits.edge _ _ _ _ e).2.2
  have hc := r.cursor _ _ _ _ e
  omega

theorem Law.upperBucket_spec (law : m.Law P) (r : m.Inspecting P k h 0 0 s)
    (hlo : k < h) (hhi : h ≤ 2*k+1) :
    Ensures (m.Inspecting P k (h+1) 0 0) (m.Hit P) (m.upperBucket k h s) := by
  apply Ensures.map (Q := m.Inspecting P k h m.width 0) _ (fun _ h => h.endBucket)
  refine sweep_spec (fun i => m.Inspecting P k h i 0) _ s r ?_
  intro i hi t ht
  apply Ensures.map (Q := m.Inspecting P k h i m.width) _ (fun _ h => h.endRow)
  exact sweep_spec (m.Inspecting P k h i) _ t ht
    (fun _ hj _ g => law.inspectOne_spec g hlo hhi hi hj)

theorem Law.upper_spec (law : m.Law P) (r : m.Grown P k s) :
    Ensures (m.Ready P (k+1)) (m.Hit P) (m.upper k s) := by
  apply Ensures.map (Q := m.Inspecting P k (k+1+(k+1)) 0 0) _ (fun _ h => h.finish)
  refine sweep_spec (fun a => m.Inspecting P k (k+1+a) 0 0) _ s r.start ?_
  intro a ha t ht
  exact law.upperBucket_spec (h := k+1+a) ht (by omega) (by omega)

theorem Law.round_spec (law : m.Law P) (r : m.Ready P k s) :
    Ensures (m.Ready P (k+1)) (m.Hit P) (m.round k s) :=
  (law.lower_spec r).next (fun _ t => law.upper_spec t)

/-- Initially every level sum is nonnegative and odd by bipartiteness. -/
theorem initial (ok : P s) (f : m.Fits s) : m.Ready P 0 s := by
  refine ⟨ok,f,?_,fun _ _ _ _ => Nat.zero_le _⟩
  intro p a q b e
  have := (f.edge _ _ _ _ e).2.2
  omega

theorem Law.rounds_spec (law : m.Law P) (ok : P s) (f : m.Fits s) (k : ℕ) :
    Ensures (m.Ready P k) (m.Hit P) (m.rounds k s) :=
  sweep_spec (m.Ready P) k s (initial ok f) (fun _ _ _ h => law.round_spec h)

/-- After k unsuccessful complete rounds and the lower part of round k,
all external labeled contacts have level sum at least 2*k+1 and every
remaining unseen contact begins at level at least k+1. -/
theorem Law.freeze_spec (law : m.Law P) (ok : P s) (f : m.Fits s) (k : ℕ) :
    Ensures (m.Grown P k) (m.Hit P) (m.freeze k s) :=
  (law.rounds_spec ok f k).next (fun _ h => law.lower_spec h)

theorem Law.stopped (law : m.Law P) (ok : P s) (f : m.Fits s)
    {t : S} (endRun : m.freeze k s = .done t) : m.Grown P k t := by
  have h := law.freeze_spec ok f k
  rw [endRun] at h
  exact h

end UMP.HI.Model
