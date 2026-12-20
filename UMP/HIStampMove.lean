import UMP.HIStampStep

/-!
# Whole-line mergers and uniqueness of the split dummy

The same argument works with a fresh bud or with a shared bud.
For each previously created cut, the newly inserted endpoints are both
absent. This retains the original split witness without reassigning it.
-/

namespace UMP.HI.Model.Frame
open Frozen Finset

variable {V F : Type} {f g : Frame V F} {H : Finset V} {k : ℕ}
    {J : Finset V} {E D D' : Finset (V × V)} {x y : V}

structure Whole (J : Finset V) (E D : Finset (V × V)) (H : Finset V) : Prop where
  roots : ∀ x ∈ J, x ∉ H
  real : ∀ e ∈ E, e.1 ∈ H ↔ e.2 ∈ H
  split : H.Nonempty → Chart.TipCut D H

theorem Whole.empty (J : Finset V) (E D : Finset (V × V)) : Whole J E D ∅ := by
  constructor <;> simp

theorem Whole.closed (shape : Whole J E D H) {e} (he : e ∈ D) (hy : e.2 ∈ H) :
    e.1 ∈ H := by
  obtain ⟨b,_,_,out,other⟩ := shape.split ⟨_,hy⟩
  exact (other e he (fun eq => out (eq ▸ hy))).mpr hy

theorem Whole.of_mask (mask : V → Bool) (e : V × V)
    (defn : ∀ x, x ∈ H ↔ mask x = true ∧ x ≠ e.2)
    (roots : ∀ x ∈ J, mask x = false)
    (real : ∀ a ∈ E, mask a.1 = mask a.2 ∧ a.1 ≠ e.2 ∧ a.2 ≠ e.2)
    (mem : e ∈ D) (inside : mask e.1 = true) (ne : e.1 ≠ e.2)
    (dummy : ∀ q ∈ D, q ≠ e → mask q.1 = mask q.2 ∧ q.1 ≠ e.2 ∧ q.2 ≠ e.2) :
    Whole J E D H := by
  have both (a : V × V) (h : mask a.1 = mask a.2 ∧ a.1 ≠ e.2 ∧ a.2 ≠ e.2) :
      a.1 ∈ H ↔ a.2 ∈ H := by
    simp [defn,h.1,h.2.1,h.2.2]
  refine ⟨fun x hx h => ?_,fun a ha => both _ (real a ha),fun _ => ?_⟩
  · exact Bool.noConfusion ((roots x hx).symm.trans ((defn x).mp h).1)
  · exact ⟨e,mem,(defn _).mpr ⟨inside,ne⟩,fun h => ((defn _).mp h).2 rfl,
      fun q hq n => both _ (dummy q hq n)⟩

/-- New tips use precisely the level of their bud's predecessor. -/
structure Inserted (f g : Frame V F) (H : Finset V) (e : V × V) : Prop where
  fresh : ∀ K ∈ f.cuts, e.1 ∉ K ∧ e.2 ∉ K
  inside : e.1 ∈ H
  outside : e.2 ∉ H
  bud : g.o.known e.2 ∧ ¬g.o.labeled e.2
  copy : g.o.level e.1 = g.o.level (g.o.parent e.2)

theorem Inserted.pair {e : V × V} (a : Inserted f g H e) (u : Change f g k H) :
    g.Pair 0 e.1 e.2 :=
  ⟨u.label_inside _ a.inside,.inl ⟨u.keep_outside (fun K hK both =>
    (a.fresh K hK).1 both.1) a.outside,a.bud.1,a.bud.2,a.copy⟩⟩

structure Update (f g : Frame V F) (k : ℕ) (J : Finset V) (E D D' : Finset (V × V))
    (H : Finset V) : Prop where
  change : Change f g k H
  shape : Whole J E D' H
  extend : D ⊆ D'
  inserted : ∀ e ∈ D', e ∉ D → Inserted f g H e
  discover : ∀ e ∈ E, f.Blank e.1 → f.Blank e.2 → Discover g k H e.1 e.2

theorem Stamps.update (st : f.Stamps J E D) (u : Update f g k J E D D' H) :
    g.Stamps J E D' := by
  constructor
  · intro x hx
    obtain ⟨l,eq⟩ := st.roots x hx
    exact ⟨(u.change.stable _ l).1,(u.change.stable _ l).2.trans eq⟩
  · exact fun e he => u.change.real (st.real e he) (u.shape.real e he) (u.discover e he)
  · intro e he
    by_cases h : e ∈ D
    · exact u.change.pair (st.dummy e h) (u.shape.closed he)
    · exact (u.inserted e he h).pair u.change
  · intro K hK
    rcases u.change.cases_cut hK with ⟨rfl,_⟩|old
    · exact u.shape.roots
    · exact st.outside K old
  · intro K hK
    rcases u.change.cases_cut hK with ⟨rfl,_⟩|old
    · exact u.shape.real
    · exact st.complete K old
  · intro K hK
    rcases u.change.cases_cut hK with ⟨rfl,ne⟩|old
    · exact u.shape.split ne
    obtain ⟨e,he,hl,hr,other⟩ := st.split K old
    refine ⟨e,u.extend he,hl,hr,?_⟩
    intro a ha hne
    by_cases h : a ∈ D
    · exact other a h hne
    · have hs := (u.inserted a ha h).fresh K old
      exact iff_of_false hs.1 hs.2

end UMP.HI.Model.Frame
