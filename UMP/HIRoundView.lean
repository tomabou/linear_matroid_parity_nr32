import UMP.HIPivotOrder
import UMP.HIRoundFreeze

/-!
# Reading the root and internal contacts of a current HI search state

A complete nontrivial block has one missing bud. Its other vertices
lie in a common cut. A source or an unmerged real pair has no internal
edge. This accounts for every labeled-labeled contact without a common
cut, including the possibility of a retired endpoint.
-/

namespace UMP.HI.Model
open Frozen

variable {S V F : Type} [Field F]

structure Frame (V F : Type) where
  A : V → V → F
  o : Tree V
  cuts : Finset (Finset V)
  tick : Finset V → ℕ

variable {m : Model S V} {f : Frame V F} {s : S} {x y : V}

namespace Frame

def Outside (f : Frame V F) (x y : V) :=
  ∀ K ∈ f.cuts, ¬(x ∈ K ∧ y ∈ K)

omit [Field F] in
theorem Outside.swap (h : f.Outside x y) : f.Outside y x :=
  fun K hk hxy => h K hk hxy.symm

def First (f : Frame V F) (x y : V) (H : Finset V) :=
  H ∈ f.cuts ∧ x ∈ H ∧ y ∈ H ∧ ∀ K ∈ f.cuts, x ∈ K → y ∈ K → H ⊆ K

/-- The one unlabeled bud is the only possible omission from the
cut of a nontrivial block. The numerical row of a tip or a retired
vertex has no external neighbor (BT2). -/
structure Sound (f : Frame V F) (m : Model S V) (s : S) : Prop where
  ordered : m.Ordered s f.A f.o
  edge : ∀ x y, m.edge s x y = true ↔ Adj f.A x y
  active : ∀ x y, f.o.labeled x → Adj f.A x y → m.separate s x y = true →
    ∃ i, m.vl s (f.o.level x) i = some x
  block : ∀ x y, Adj f.A x y → m.separate s x y ≠ true →
    ∃ K ∈ f.cuts, ∃ b, f.o.known b ∧ ¬f.o.labeled b ∧
      (x ∈ K ∨ x = b) ∧ (y ∈ K ∨ y = b)
  covered : ∀ K ∈ f.cuts, ∀ x ∈ K, f.o.labeled x

theorem Sound.apart (ok : f.Sound m s) (a : f.Outside x y) (e : Adj f.A x y)
    (hx : f.o.labeled x) (hy : f.o.labeled y ∨ ¬f.o.known y) :
    m.separate s x y = true := by
  by_contra n
  obtain ⟨K,hK,b,kb,nb,mx,my⟩ := ok.block x y e n
  have xx := mx.resolve_right (fun h => nb (h ▸ hx))
  rcases my with yy | rfl
  · exact a K hK ⟨xx,yy⟩
  · exact hy.elim nb (fun h => h kb)

theorem Sound.visible (ok : f.Sound m s) (a : f.Outside x y) (e : Adj f.A x y)
    (hx : f.o.labeled x) (hy : f.o.labeled y) :
    m.Visible s x y (f.o.level x) (f.o.level y) := by
  have xy := ok.apart a e hx (.inl hy)
  have yx := ok.apart a.swap e.symm hy (.inl hx)
  obtain ⟨i,hi⟩ := ok.active x y hx e xy
  obtain ⟨j,hj⟩ := ok.active y x hy e.symm yx
  refine ⟨i,j,hi,hj,?_⟩
  rcases le_total (f.o.level y) (f.o.level x) with he | he
  · exact .inl ⟨he,x,y,hi,hj,(ok.edge _ _).mpr e,xy⟩
  · exact .inr ⟨he,y,x,hj,hi,(ok.edge _ _).mpr e.symm,yx⟩

theorem Sound.unseen (ok : f.Sound m s) (a : f.Outside x y) (e : Adj f.A x y)
    (hx : f.o.labeled x) (ny : ¬f.o.known y)
    {j : ℕ} (hi : m.input j = some y) (u : m.unseen s y = true) :
    m.UnseenEdge s x y (f.o.level x) j := by
  obtain ⟨i,h⟩ := ok.active x y hx e (ok.apart a e hx (.inr ny))
  exact ⟨i,h,hi,x,y,h,hi,u,(ok.edge _ _).mpr e⟩

theorem Sound.parent (ok : f.Sound m s) (kx : f.o.known x) (ly : f.o.labeled y)
    (e : Adj f.A x y) : f.o.level (f.o.parent x) ≤ f.o.level y :=
  ok.ordered.monotone _ _ (ok.ordered.pred _ kx) ly (ok.ordered.so1 _ _ kx ly e)

/-- Read directly from a vertex's label, original input index or
predecessor, respectively. -/
inductive Represents (f : Frame V F) (m : Model S V) (s : S) (k : ℕ)
    (x : V) : Status → Prop where
  | old (h : f.o.labeled x) : Represents f m s k x (.old (f.o.level x))
  | unseen (j : ℕ) (n : ¬f.o.known x) (missing : ¬f.o.labeled x) (i : m.input j = some x) (u : m.unseen s x = true) :
      Represents f m s k x (.unseen j)
  | pending (known : f.o.known x) (n : ¬f.o.labeled x)
      (h : f.o.level (f.o.parent x) ≤ k) :
      Represents f m s k x (.pending (f.o.level (f.o.parent x)))

variable {k : ℕ} {u v : Status}

omit [Field F] in
theorem Represents.valid (h : f.Represents m s k x u) : u.valid k := by
  cases h <;> simp_all only [Status.valid]

theorem Sound.contact (ok : f.Sound m s) (a : f.Outside x y) (e : Adj f.A x y)
    (r : f.Represents m s k x u) (t : f.Represents m s k y v) : m.Contact s x y u v := by
  cases r <;> cases t <;> simp only [Contact]
  · exact ok.visible a e (by assumption) (by assumption)
  · exact ok.unseen a e (by assumption) (by assumption) (by assumption) (by assumption)
  · exact ok.parent (by assumption) (by assumption) e.symm
  · exact ok.unseen a.swap e.symm (by assumption) (by assumption) (by assumption) (by assumption)
  · exact ok.parent (by assumption) (by assumption) e

end Frame
end UMP.HI.Model
