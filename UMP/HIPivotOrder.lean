import UMP.HIPivotSchedule

/-!
# Ordinary Blossom, from search order to scan order

We isolate the hypotheses about the *old* search tree, the label
rule for the two suffixes, and the append rule for VL. From these
and the numerical pivot we derive Claim 4.19 and the level and slot
comparisons needed by the upper scan (4.20–4.22). There is no
assumption on the order of the contacts of the resulting matrix.
-/

namespace UMP.HI.Model

variable {S V F : Type} [Field F] {m : Model S V} {s t : S}
  {new : V → Prop} {A : V → V → F} {k h i j : ℕ} {u v : V}

/-- On either endpoint of a known line, parent denotes ρ of its upper
endpoint. Levels and ranks are consulted only on labeled vertices. -/
structure Tree (V : Type) where
  upper : V → V
  parent : V → V
  known : V → Prop
  labeled : V → Prop
  rank : V → ℕ
  level : V → ℕ

/-- Prior invariants. SO2 is restricted to active contacts across
different maximal blocks. Entry says that an upper vertex with parent
in another block is that block's unlabeled entrance. -/
structure Ordered (m : Model S V) (s : S) (A : V → V → F) (o : Tree V) : Prop where
  slots : ∀ p a x, m.vl s p a = some x → o.labeled x ∧ o.level x = p
  pred : ∀ x, o.known x → o.labeled (o.parent x)
  unique : ∀ x y, o.labeled x → o.labeled y → o.rank x = o.rank y → x = y
  monotone : ∀ x y, o.labeled x → o.labeled y → o.rank x ≤ o.rank y → o.level x ≤ o.level y
  so1 : ∀ x y, o.known x → o.labeled y → Adj A x y → o.rank (o.parent x) ≤ o.rank y
  so2 : ∀ x, o.known x → m.separate s x (o.parent x) = true →
    Adj A x (o.parent x) → o.upper x = x
  entry : ∀ x, o.known x → o.upper x = x → m.separate s x (o.parent x) = true → ¬o.labeled x

variable {o : Tree V} {d : Step2 V}

/-- Geometry of an ordinary call with a new dummy. The rank comparison
is the ancestor bound of Remark 4.7 and Lemma 4.13. -/
structure Branch (m : Model S V) (s : S) (o : Tree V) (d : Step2 V) : Prop where
  root : o.labeled d.c
  ancestor : ∀ x, d.old x → d.inside x = true →
    o.known x ∧ o.rank d.c ≤ o.rank (o.parent x)
  below : ∀ x, d.old x → d.inside x = true → m.separate s x d.c = true

/-- The inside endpoint of every potential old-old change is an
unlabeled upper child of the predecessor. This also applies to contact
deletions, independently of whether the contact was scanned. -/
theorem Ordered.child (ord : m.Ordered s A o) (br : m.Branch s o d)
    {x : V} (hx : d.old x) (inside : d.inside x = true) (e : Adj A x d.c) :
    o.parent x = d.c ∧ o.upper x = x ∧ ¬o.labeled x := by
  obtain ⟨known,lo⟩ := br.ancestor x hx inside
  have hi := ord.so1 x d.c known br.root e
  have eq := ord.unique _ _ (ord.pred x known) br.root (Nat.le_antisymm hi lo)
  have sep : m.separate s x (o.parent x) = true := eq.symm ▸ br.below x hx inside
  have up := ord.so2 x known sep (eq.symm ▸ e)
  exact ⟨eq,up,ord.entry x known up sep⟩

theorem Ordered.changed [DecidableEq V] (ord : m.Ordered s A o) (br : m.Branch s o d)
    {x y : V} (hx : d.old x) (hy : d.old y) (inside : d.inside x = true)
    (diff : ¬(Adj (d.after A) x y ↔ Adj A x y)) :
    o.parent x = d.c ∧ o.upper x = x ∧ ¬o.labeled x := by
  rcases Step2.edge_change diff with n | n | a | a
  · contradiction
  · contradiction
  · exact ord.child br hx inside a.2.2.1
  · exact absurd (inside.symm.trans a.2.1) (by decide)

/-- The relation carried by the old witness records that the
displaced contact has the same predecessor as the exposed one. -/
def Tree.via (o : Tree V) (x z : V) := o.known z ∧ o.parent x = o.parent z

theorem Ordered.pivot [DecidableEq V] {base : V → Bool}
    (ord : m.Ordered s A o) (br : m.Branch s o d) (valid : d.Valid base A)
    (post : ∀ x y, m.edge t x y = true ↔ Adj (d.after A) x y)
    (live : ∀ p a x, m.vl t p a = some x → d.old x)
    (out : ∀ y, m.unseen t y = true → d.inside y = false)
    (label : ∀ x, d.old x → d.inside x = true → ¬o.labeled x → new x) :
    m.Source t A new o.via := by
  apply Source.pivot valid post live out
  intro x hx inside e
  obtain ⟨px,_,nx⟩ := ord.child br hx inside e
  obtain ⟨pg,_,_⟩ := ord.child br valid.old_g valid.gone valid.arc.symm
  exact ⟨label x hx inside nx,(br.ancestor _ valid.old_g valid.gone).1,px.trans pg.symm⟩

/-- The trigger and the local effect of labeling a suffix. An old
unlabeled ancestor has predecessor no later than that of the high
endpoint or no later than the low endpoint itself. -/
structure Suffix (m : Model S V) (s t : S) (o : Tree V) (new : V → Prop)
    (k h i j : ℕ) (u v : V) : Prop where
  high : m.vl s h i = some u
  low : m.vl s (2*k+1-h) j = some v
  trigger : m.edge s u v = true
  merged : m.separate t u v = false
  upper : o.known u
  ancestor : ∀ x, new x → o.known x ∧
    (o.rank (o.parent x) ≤ o.rank (o.parent u) ∨ o.rank (o.parent x) ≤ o.rank v)
  sum : ∀ p a x, m.vl t p a = some x → new x → p + o.level (o.parent x) = 2*k+1
  append : ∀ p a b x y, m.vl s p a = some x → m.vl t p b = some y → new y → a < b

/-- HI 4.20, retaining the bound on the predecessor itself. -/
theorem Slots.late (r : m.Slots s t A new) (ord : m.Ordered s A o)
    (sf : m.Suffix s t o new k h i j u v) {x : V} (nx : new x) :
    o.level (o.parent x) ≤ 2*k+1-h := by
  obtain ⟨lv,eq⟩ := ord.slots _ _ _ sf.low
  obtain ⟨kx,a⟩ := sf.ancestor _ nx
  have bound := ord.so1 u v sf.upper lv ((r.old _ _).mp sf.trigger)
  rw [← eq]
  exact ord.monotone _ _ (ord.pred x kx) lv (a.elim (fun h => h.trans bound) id)

/-- The prior SO1 bound applies even if x and y were not previously
adjacent: the displaced witness z supplies the needed old contact. -/
theorem Ordered.partner (ord : m.Ordered s A o) {q b : ℕ} {x y : V}
    (kx : o.known x) (sy : m.vl s q b = some y)
    (w : Adj A x y ∨ ∃ z, o.via x z ∧ Adj A z y) :
    o.level (o.parent x) ≤ q := by
  obtain ⟨ly,eq⟩ := ord.slots _ _ _ sy
  rw [← eq]
  apply ord.monotone _ _ (ord.pred x kx) ly
  rcases w with old | ⟨z,⟨kz,eq⟩,zy⟩
  · exact ord.so1 x y kx ly old
  · rw [eq]
    exact ord.so1 z y kz ly zy

/-- HI 4.21–4.22 in the slot-indexed scan. Both reused and fresh
dummy cases feed the same theorem via Slots.stay and Ordered.pivot. -/
theorem Slots.merger (r : m.Slots s t A new) (ord : m.Ordered s A o)
    (sf : m.Suffix s t o new k h i j u v) (src : m.Source t A new o.via)
    (kh : k < h) : m.Merger s t k h i j := by
  have age : ∀ p a x, m.vl t p a = some x → new x → k+1 ≤ p := by
    intro p a x px nx
    have lo := r.late ord sf nx
    have sum := sf.sum p a x px nx
    omega
  refine ⟨?_,r.free src age,?_⟩
  · rintro ⟨_,x,y,px,qy,_,sep⟩
    have ex := r.same _ _ _ _ sf.high px
    have ey := r.same _ _ _ _ sf.low qy
    rw [← ex,← ey,sf.merged] at sep
    contradiction
  · intro p a q b e
    rcases r.edge src p a q b e with old | ⟨x,y,px,nx,sy,w⟩ | ⟨y,qy,ny⟩
    · exact .inl old
    · refine .inr (.inl ⟨_,sf.sum p a x px nx,ord.partner (sf.ancestor _ nx).1 sy w,
        r.late ord sf nx,?_⟩)
      intro eq
      subst p
      exact sf.append _ _ _ _ _ sf.high px nx
    · exact .inr (.inr (age q b y qy ny))

end UMP.HI.Model
