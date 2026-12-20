import UMP.HIPivotGrow
import UMP.HIRoundScan

/-!
# Connecting the local pivot proofs to the executable round scans

The two guards need witnesses to the local changes in slots, levels,
parent order and entries. Neither a global ordering of edges nor the
parity of any live contact is an assumption on the update.
-/

namespace UMP.HI.Model

variable {S V F : Type} [Field F] {m : Model S V} {s t : S} {base : V → Bool}
  {A : V → V → F} {new : V → Prop} {via : V → V → Prop}

/-- The super-singletons start on the row side, at level zero. -/
structure Bins (m : Model S V) (s : S) (base : V → Bool) : Prop where
  slot : ∀ p i x, m.vl s p i = some x → i < m.width
  input : ∀ j y, m.input j = some y → j < m.inputs
  side : ∀ p i x, m.vl s p i = some x → (base x = true ↔ p%2 = 0)

theorem Bins.fits (b : m.Bins s base) (bi : Bipartite base A)
    (rep : ∀ x y, m.edge s x y = true ↔ Adj A x y) : m.Fits s := by
  constructor
  · rintro p i j ⟨x,y,hx,hy,_⟩
    exact ⟨b.slot _ _ _ hx,b.input _ _ hy⟩
  · rintro p i q j ⟨_,x,y,hx,hy,e,_⟩
    refine ⟨b.slot _ _ _ hx,b.slot _ _ _ hy,?_⟩
    have ne := bi.flip ((rep x y).mp e)
    have a := b.side _ _ _ hx
    have c := b.side _ _ _ hy
    cases ex : base x <;> cases ey : base y <;> simp [ex,ey] at ne a c <;> omega

theorem Bins.odd_row {k i j : ℕ} {x y : V} (b : m.Bins s base)
    (bi : Bipartite base A) (rep : ∀ x y, m.edge s x y = true ↔ Adj A x y)
    (odd : k%2 = 1) (slot : m.vl s k i = some x) (_input : m.input j = some y)
    (edge : m.edge s x y = true) : base y = true := by
  have ne := bi.flip ((rep x y).mp edge)
  have nx : base x ≠ true := fun h => absurd ((b.side _ _ _ slot).mp h) (by omega)
  cases ex : base x <;> cases ey : base y <;> simp_all

variable [DecidableEq V]

/-- Two possible updates of the numerical representation, with a local
obligation on the *old* neighborhood of the predecessor in the insertion
case. Use Ordered.child for an ordinary merger. -/
inductive Numerical (m : Model S V) (s t : S) (base : V → Bool) (A : V → V → F)
    (new : V → Prop) (via : V → V → Prop) : Prop
  | stay (bi : Bipartite base A) (same : ∀ x y, m.edge t x y = m.edge s x y)
  | pivot (d : Step2 V) (valid : d.Valid base A)
      (post : ∀ x y, m.edge t x y = true ↔ Adj (d.after A) x y)
      (live : ∀ p a x, m.vl t p a = some x → d.old x)
      (out : ∀ y, m.unseen t y = true → d.inside y = false)
      (mark : ∀ x, d.old x → d.inside x = true → Adj A x d.c → new x ∧ via x d.g)

theorem Numerical.spec (op : m.Numerical s t base A new via) (r : m.Slots s t A new)
    (b : m.Bins t base) : m.Fits t ∧ m.Source t A new via := by
  cases op with
  | stay bi same =>
    exact ⟨b.fits bi (fun x y => by rw [same,r.old]),r.stay same⟩
  | pivot d valid post live out mark =>
    exact ⟨b.fits valid.preserved post,.pivot valid post live out mark⟩

theorem Numerical.ordinary {d : Step2 V} {o : Tree V}
    (ord : m.Ordered s A o) (br : m.Branch s o d) (valid : d.Valid base A)
    (post : ∀ x y, m.edge t x y = true ↔ Adj (d.after A) x y)
    (live : ∀ p a x, m.vl t p a = some x → d.old x)
    (out : ∀ y, m.unseen t y = true → d.inside y = false)
    (label : ∀ x, d.old x → d.inside x = true → ¬o.labeled x → new x) :
    m.Numerical s t base A new o.via := by
  apply Numerical.pivot d valid post live out
  intro x hx inside e
  obtain ⟨px,_,nx⟩ := ord.child br hx inside e
  obtain ⟨pg,_,_⟩ := ord.child br valid.old_g valid.gone valid.arc.symm
  exact ⟨label x hx inside nx,(br.ancestor _ valid.old_g valid.gone).1,px.trans pg.symm⟩

theorem Numerical.immediate {d : Step2 V}
    (valid : d.Valid base A)
    (post : ∀ x y, m.edge t x y = true ↔ Adj (d.after A) x y)
    (live : ∀ p a x, m.vl t p a = some x → d.old x)
    (out : ∀ y, m.unseen t y = true → d.inside y = false)
    (line : ∀ x, d.old x → d.inside x = true → new x) :
    m.Numerical s t base A new (fun _ z => new z) :=
  .pivot d valid post live out
    (fun x hx hi _ => ⟨line x hx hi,line _ valid.old_g valid.gone⟩)

/-- Field-valued certificates for the local steps. The preserved
state invariant P may include the search-tree and slot data. -/
structure Updates (m : Model S V) (F : Type) [Field F] (P : S → Prop) : Prop where
  grow : ∀ {s k i j u v}, m.Growing P k i j s → i < m.width → j < m.inputs →
    m.vl s k i = some u → m.input j = some v → m.unseen s v = true → m.edge s u v = true →
    let t := m.discover s k u v (m.edge s u (m.mate v))
    P t ∧ ∃ (A : V → V → F) (base : V → Bool) (new : V → Prop), m.Slots s t A new ∧ m.Bins t base ∧
      m.Numerical s t base A new (fun _ z => new z) ∧ m.unseen t v = false ∧
      (∀ x, new x → m.unseen s x = true ∧ ∃ a, m.input a = some x) ∧
      (∀ p a x, m.vl t p a = some x → new x → p = k+1)
  shrink : ∀ {s k h i j u v}, m.Inspecting P k h i j s → k < h → h ≤ 2*k+1 →
    i < m.width → j < m.width → m.vl s h i = some u → m.vl s (2*k+1-h) j = some v →
    m.edge s u v = true → m.separate s u v = true → m.sameRoot s u v = true →
    let t := m.merge s k u v
    P t ∧ ∃ (A : V → V → F) (base : V → Bool) (new : V → Prop) (o : Tree V), m.Slots s t A new ∧ m.Bins t base ∧
      m.Numerical s t base A new o.via ∧ m.Ordered s A o ∧ m.Suffix s t o new k h i j u v

variable {P : S → Prop}

theorem Updates.law (up : m.Updates F P) : m.Law P where
  grow := by
    intro s k i j u v scan hi hj hu hv uv e
    obtain ⟨good,A,base,new,r,b,op,seen,fresh,age⟩ := up.grow scan hi hj hu hv uv e
    obtain ⟨fit,src⟩ := op.spec r b
    exact ⟨good,fit,r.discovery src scan hv seen fresh age⟩
  shrink := by
    intro s k h i j u v scan kh hh hi hj hu hv e sep same
    obtain ⟨good,A,base,new,o,r,b,op,ord,sf⟩ := up.shrink scan kh hh hi hj hu hv e sep same
    obtain ⟨fit,src⟩ := op.spec r b
    exact ⟨good,fit,r.merger ord sf src kh⟩

end UMP.HI.Model
