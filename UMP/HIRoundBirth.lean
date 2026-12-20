import UMP.HIRoundView

/-!
# Contact classification for each of the three kinds of merger

An old edge first internalized in a new cut may be an edge to the
previous bud of a smaller blossom. Its other endpoint need not be
active. SO1 applies directly. For a new tip, the pivot formula and
Claim 4.19 identify the predecessor of every neighboring old vertex.
-/

namespace UMP.HI.Model

variable {S V F : Type} {m : Model S V} {f g : Frame V F}
  {s : S} {x y : V} {k : ℕ} {p q : ℕ}

theorem Birth.swap (z : m.Birth s k x y p q) : m.Birth s k y x q p := by
  cases z with
  | visible h =>
    obtain ⟨i,j,a,b,c⟩ := h
    exact .visible ⟨j,i,b,a,c.symm⟩
  | upperLeft => exact .upperRight _ _ (by assumption) (by assumption)
  | upperRight => exact .upperLeft _ _ (by assumption) (by assumption)
  | immediate => exact .immediate

namespace Frame

/-- Affected old vertices are either already labeled or acquire the
complementary label at Step 4. The formula also applies to g, despite
its absence from the new queue. -/
structure Grant (f g : Frame V F) (k : ℕ) (x : V) : Prop where
  keep : f.o.labeled x → g.o.level x = f.o.level x
  give : ¬f.o.labeled x → f.o.known x ∧ f.o.level (f.o.parent x) ≤ k ∧
    g.o.level x = 2*k+1-f.o.level (f.o.parent x)

variable [Field F]

theorem Sound.newOld (ok : f.Sound m s) (ex : ¬f.o.labeled x) (e : Adj f.A x y)
    (a : f.Grant g k x) (b : f.Grant g k y) :
    m.Birth s k x y (g.o.level x) (g.o.level y) := by
  obtain ⟨known,lo,hx⟩ := a.give ex
  rw [hx]
  apply Birth.upperLeft _ _ lo
  by_cases old : f.o.labeled y
  · rw [b.keep old]
    exact ok.parent known old e
  · obtain ⟨_,le,eq⟩ := b.give old
    omega

theorem Sound.internal (ok : f.Sound m s) (ext : f.Outside x y) (e : Adj f.A x y)
    (a : f.Grant g k x) (b : f.Grant g k y) :
    m.Birth s k x y (g.o.level x) (g.o.level y) := by
  by_cases hx : f.o.labeled x
  · by_cases hy : f.o.labeled y
    · rw [a.keep hx,b.keep hy]
      exact .visible (ok.visible ext e hx hy)
    · exact (ok.newOld hy e.symm b a).swap
  · exact ok.newOld hx e a b

variable [DecidableEq V] {d : Step2 V} {H : Finset V} {base : V → Bool}

/-- One pivot and the corresponding cut. The outside bud belongs
to the numerical mask but is absent from the cut. -/
structure Insertion (f g : Frame V F) (d : Step2 V) (base : V → Bool) (H : Finset V) : Prop where
  valid : d.Valid base f.A
  update : g.A = d.after f.A
  cut : ∀ x, x ∈ H ↔ d.inside x = true ∧ x ≠ d.bud
  tip : g.o.level d.tip = f.o.level d.c

theorem Insertion.oldAdj (v : Insertion f g d base H) (hx : d.old x) (hy : d.old y)
    (side : d.inside x = d.inside y) (e : Adj g.A x y) : Adj f.A x y := by
  by_contra n
  rw [v.update] at e
  rcases Step2.added hx hy e n with a|a
  · exact Bool.noConfusion (a.1.symm.trans (side.trans a.2.1))
  · exact Bool.noConfusion (a.1.symm.trans (side.symm.trans a.2.1))

theorem Insertion.tipOld (v : Insertion f g d base H) (hy : y ∈ H)
    (e : Adj g.A d.tip y) : d.old y ∧ Adj f.A d.c y := by
  rw [v.update] at e
  have old : d.old y := ⟨((v.cut y).mp hy).2,
    fun eq => (v.valid.preserved.flip e) (congrArg base eq.symm)⟩
  exact ⟨old, ((v.valid.tip old).mp e).2⟩

/-- The non-bud endpoint of a fresh-tip contact has the complementary
level. This gives equality for the cut without an active slot for g. -/
theorem Insertion.contact (v : Insertion f g d base H)
    (tip : ∀ z, d.old z → z ∈ H → Adj f.A d.c z →
      f.o.level d.c ≤ k ∧ g.o.level z = 2*k+1-f.o.level d.c)
    (pair : ∀ x y, d.old x → d.old y → x ∈ H → y ∈ H → f.Outside x y → Adj f.A x y →
      m.Birth s k x y (g.o.level x) (g.o.level y))
    (hx : x ∈ H) (hy : y ∈ H) (ext : f.Outside x y) (e : Adj g.A x y) :
    m.Birth s k x y (g.o.level x) (g.o.level y) := by
  by_cases tx : x = d.tip
  · subst x
    obtain ⟨oy,arc⟩ := v.tipOld hy e
    obtain ⟨lo,eq⟩ := tip y oy hy arc
    rw [v.tip,eq]
    exact .upperRight _ _ lo le_rfl
  by_cases ty : y = d.tip
  · subst y
    obtain ⟨ox,arc⟩ := v.tipOld hx e.symm
    obtain ⟨lo,eq⟩ := tip x ox hx arc
    rw [v.tip,eq]
    exact .upperLeft _ _ lo le_rfl
  obtain ⟨xi,xb⟩ := (v.cut _).mp hx
  obtain ⟨yi,yb⟩ := (v.cut _).mp hy
  have ox : d.old x := ⟨xb,tx⟩
  have oy : d.old y := ⟨yb,ty⟩
  exact pair x y ox oy hx hy ext (v.oldAdj ox oy (xi.trans yi.symm) e)

theorem Insertion.ordinary (v : Insertion f g d base H) (ok : f.Sound m s)
    (br : m.Branch s f.o d) (grant : ∀ x, d.old x → x ∈ H → f.Grant g k x)
    (hx : x ∈ H) (hy : y ∈ H) (ext : f.Outside x y) (e : Adj g.A x y) :
    m.Birth s k x y (g.o.level x) (g.o.level y) := by
  refine v.contact ?_ ?_ hx hy ext e
  · intro z old hz arc
    obtain ⟨par,_,n⟩ := ok.ordered.child br old ((v.cut _).mp hz).1 arc.symm
    obtain ⟨_,lo,eq⟩ := (grant _ old hz).give n
    rw [par] at lo eq
    exact ⟨lo,eq⟩
  · intro a b oa ob ha hb out edge
    exact ok.internal out edge (grant _ oa ha) (grant _ ob hb)

theorem Insertion.immediate (v : Insertion f g d base H) (pred : f.o.level d.c = k)
    (age : ∀ x, d.old x → x ∈ H → g.o.level x = k+1)
    (hx : x ∈ H) (hy : y ∈ H) (ext : f.Outside x y) (e : Adj g.A x y) :
    m.Birth s k x y (g.o.level x) (g.o.level y) := by
  refine v.contact ?_ ?_ hx hy ext e
  · intro z oz hz _
    rw [pred,age z oz hz]
    omega
  · intro a b oa ob ha hb _ _
    rw [age a oa ha, age b ob hb]
    exact .immediate

end Frame
end UMP.HI.Model
