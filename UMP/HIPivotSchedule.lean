import UMP.HIPivotContact
import UMP.HIRoundMove

/-!
# Accounting for contacts in the two scans

A contact seen after the operation either existed previously, or can
be traced back to a contact of the displaced vertex. In the latter
case we keep the relation between that vertex and the new label. For
Grow this is membership in the discovered line. For a normal Blossom
this is equality of predecessors (Claim 4.19).
-/

namespace UMP.HI.Model

variable {S V F : Type} [Field F] (m : Model S V)

/-- Bookkeeping for persistent slot numbers. Clearing a slot is allowed. -/
structure Slots (s t : S) (A : V → V → F) (new : V → Prop) : Prop where
  old : ∀ x y, m.edge s x y = true ↔ Adj A x y
  kept : ∀ p a x, m.vl t p a = some x → ¬new x → m.vl s p a = some x
  same : ∀ p a x y, m.vl s p a = some x → m.vl t p a = some y → x = y
  unseen : ∀ y, m.unseen t y = true → m.unseen s y = true
  apart : ∀ x y, m.separate t x y = true → m.separate s x y = true

/-- A fresh contact has an old witness, not necessarily involving
the newly exposed upper endpoint itself. -/
structure Source (t : S) (A : V → V → F) (new : V → Prop) (via : V → V → Prop) : Prop where
  free : ∀ p a x y, m.vl t p a = some x → m.unseen t y = true → m.edge t x y = true →
    Adj A x y ∨ new x
  pair : ∀ p a q b x y, m.vl t p a = some x → m.vl t q b = some y → m.edge t x y = true →
    Adj A x y ∨ (new x ∧ ∃ z, via x z ∧ Adj A z y) ∨ (new y ∧ ∃ z, via y z ∧ Adj A z x)

variable {m} {s t : S} {new : V → Prop} {via : V → V → Prop} {A : V → V → F}
  {k h i j : ℕ}

/-- No numerical change, including the case of reusing a dummy. -/
theorem Slots.stay (r : m.Slots s t A new) (e : ∀ x y, m.edge t x y = m.edge s x y) :
    m.Source t A new via := by
  refine ⟨?_,?_⟩
  · intro p a x y _ _ he
    exact .inl ((r.old x y).mp ((e x y) ▸ he))
  · intro p a q b x y _ _ he
    exact .inl ((r.old x y).mp ((e x y) ▸ he))

/-- The fresh bud is unlabeled, the fresh tip is omitted from VL, and
unseen inputs are outside. No assumption about a new or deleted edge
is needed. -/
theorem Source.pivot [DecidableEq V] {d : Step2 V} {base : V → Bool}
    (valid : d.Valid base A)
    (post : ∀ x y, m.edge t x y = true ↔ Adj (d.after A) x y)
    (live : ∀ p a x, m.vl t p a = some x → d.old x)
    (out : ∀ y, m.unseen t y = true → d.inside y = false)
    (mark : ∀ x, d.old x → d.inside x = true → Adj A x d.c → new x ∧ via x d.g) :
    m.Source t A new via := by
  constructor
  · intro p a x y px uy he
    by_cases was : Adj A x y
    · exact .inl was
    rcases Step2.added (live p a x px) (valid.outside (out y uy)) ((post x y).mp he) was
      with ⟨hx,_,arc,_⟩ | ⟨hy,_⟩
    · exact .inr (mark x (live p a x px) hx arc).1
    · exact absurd (hy.symm.trans (out y uy)) (by decide)
  · intro p a q b x y px qy he
    by_cases was : Adj A x y
    · exact .inl was
    rcases Step2.added (live p a x px) (live q b y qy) ((post x y).mp he) was
      with ⟨hx,_,arc,g⟩ | ⟨hy,_,arc,g⟩
    · obtain ⟨n,w⟩ := mark x (live p a x px) hx arc
      exact .inr (.inl ⟨n,d.g,w,g⟩)
    · obtain ⟨n,w⟩ := mark y (live q b y qy) hy arc
      exact .inr (.inr ⟨n,d.g,w,g⟩)

theorem Slots.free (r : m.Slots s t A new) (src : m.Source t A new via)
    (age : ∀ p a x, m.vl t p a = some x → new x → k+1 ≤ p)
    (p a b : ℕ) (e : m.Free t p a b) : m.Free s p a b ∨ k+1 ≤ p := by
  obtain ⟨x,y,px,by',uy,xy⟩ := e
  by_cases nx : new x
  · exact .inr (age p a x px nx)
  exact .inl ⟨x,y,r.kept p a x px nx,by',r.unseen y uy,
    (r.old x y).mpr ((src.free p a x y px uy xy).resolve_right nx)⟩

/-- If neither endpoint has been newly labeled, a current contact
was already present. Otherwise trace the high endpoint's contact to
a previous edge. A newly labeled low endpoint is already late enough. -/
theorem Slots.edge (r : m.Slots s t A new) (src : m.Source t A new via)
    (p a q b : ℕ) (e : m.Edge t p a q b) :
    m.Edge s p a q b ∨
    (∃ x y, m.vl t p a = some x ∧ new x ∧ m.vl s q b = some y ∧
      (Adj A x y ∨ ∃ z, via x z ∧ Adj A z y)) ∨
    ∃ y, m.vl t q b = some y ∧ new y := by
  obtain ⟨le,x,y,px,qy,xy,sep⟩ := e
  by_cases ny : new y
  · exact .inr (.inr ⟨y,qy,ny⟩)
  have sy := r.kept q b y qy ny
  rcases src.pair p a q b x y px qy xy with old | ⟨nx,w⟩ | ⟨ny',_⟩
  · by_cases nx : new x
    · exact .inr (.inl ⟨x,y,px,nx,sy,.inl old⟩)
    exact .inl ⟨le,x,y,r.kept p a x px nx,sy,(r.old x y).mpr old,r.apart x y sep⟩
  · exact .inr (.inl ⟨x,y,px,nx,sy,.inr w⟩)
  · contradiction

/-- An immediate Grow pivot involves just the two previously unseen
vertices in its old part. This case uses no search order assertion. -/
theorem Source.immediate [DecidableEq V] {d : Step2 V} {base : V → Bool}
    (valid : d.Valid base A)
    (post : ∀ x y, m.edge t x y = true ↔ Adj (d.after A) x y)
    (live : ∀ p a x, m.vl t p a = some x → d.old x)
    (out : ∀ y, m.unseen t y = true → d.inside y = false)
    (line : ∀ x, d.old x → d.inside x = true → new x) :
    m.Source t A new (fun _ z => new z) :=
  .pivot valid post live out
    (fun x hx hi _ => ⟨line x hx hi,line _ valid.old_g valid.gone⟩)

/-- Both ordinary Grow and the immediate Blossom branch use the old
lower cursor to bound the partner bucket. -/
theorem Slots.discovery {P : S → Prop} {v : V}
    (r : m.Slots s t A new) (src : m.Source t A new (fun _ z => new z))
    (scan : m.Growing P k i j s)
    (given : m.input j = some v) (seen : m.unseen t v = false)
    (fresh : ∀ x, new x → m.unseen s x = true ∧ ∃ a, m.input a = some x)
    (age : ∀ p a x, m.vl t p a = some x → new x → p = k+1) :
    m.Discovery s t k i j := by
  refine ⟨?_,r.free src (fun p a x px nx => (age p a x px nx).ge),?_⟩
  · rintro ⟨_,y,_,eq,un,_⟩
    have vy := Option.some.inj (given.symm.trans eq)
    exact Bool.noConfusion ((vy ▸ seen : m.unseen t y = false).symm.trans un)
  · intro p a q b e
    rcases r.edge src p a q b e with old | ⟨x,y,px,nx,sy,w⟩ | ⟨y,qy,ny⟩
    · exact .inl old
    · right
      obtain ⟨z,nz,zy⟩ : ∃ z, new z ∧ Adj A z y := w.elim (fun xy => ⟨x,nx,xy⟩) id
      obtain ⟨uz,c,cz⟩ := fresh z nz
      have curs := scan.free q b c ⟨y,z,sy,cz,uz,(r.old y z).mpr zy.symm⟩
      exact ⟨(age p a x px nx).ge,by omega⟩
    · have le := e.1
      have late := age q b y qy ny
      right
      omega

end UMP.HI.Model
