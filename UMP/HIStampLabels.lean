import UMP.HIStamp

/-!
# Restriction to actual minor supports and neutral auxiliary rows

Original endpoints may be selected independently for each minor.
The retained dummies are those split by at least one positive cut.
The other dummies can be eliminated in either orientation.
-/

namespace UMP.HI.Model.Frame
open Frozen Finset

variable {V F S : Type} [DecidableEq V] {f : Frame V F} {k : ℕ}
    {J : Finset V} {E D : Finset (V × V)} {σ : V → Status}
    {m : Model S V} {s : S} {B : Support V}

def retained (f : Frame V F) (k : ℕ) (D : Finset (V × V)) :=
  D.filter fun e => ∃ H ∈ f.cuts, f.tick H < f.nextTick k H ∧ Cross H e

structure Slice (f : Frame V F) (k : ℕ) (J : Finset V) (E D : Finset (V × V))
    (B : Support V) : Prop where
  cover : B.Covers
  singles : B.singles ⊆ J
  real : B.real ⊆ E
  dummy : B.dummy ⊆ D
  keep : f.retained k D ⊆ B.dummy

structure Reads (f : Frame V F) (m : Model S V) (s : S) (k : ℕ) (σ : V → Status)
    (J : Finset V) (E D : Finset (V × V)) : Prop where
  roots : ∀ x ∈ J, f.Present m s k σ x
  real : ∀ e ∈ E, f.Present m s k σ e.1 ∧ f.Present m s k σ e.2
  dummy : ∀ e ∈ D, f.Present m s k σ e.1 ∧ f.Present m s k σ e.2

theorem Stamps.labels (st : f.Stamps J E D) (r : f.Reads m s k σ J E D)
    (sub : f.Slice k J E D B) : (f.chart k σ).Labels f.time B := by
  refine ⟨sub.cover,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    have mem := sub.singles hx
    rw [(r.roots x mem).level (st.roots _ mem).1,(st.roots _ mem).2,Int.ofNat_zero]
  · exact fun H hH x hx => st.outside H hH x (sub.singles hx)
  · exact fun H hH e he => st.complete H hH e (sub.real he)
  · intro H hH pos
    obtain ⟨e,he,hl,hr,other⟩ := st.split H hH
    have hi : f.tick H < f.nextTick k H := by
      simp only [chart] at pos
      omega
    exact ⟨e,sub.keep (mem_filter.mpr ⟨he,H,hH,hi,fun h => hr (h.mp hl)⟩),hl,hr,
      fun q hq => other q (sub.dummy hq)⟩
  · intro e he
    have mem := sub.real he
    exact (st.real _ mem).freeze (r.real _ mem).1 (r.real _ mem).2
  · intro e he
    have mem := sub.dummy he
    exact (st.dummy _ mem).dummy (r.dummy _ mem).1 (r.dummy _ mem).2

def Named (p : Pivot V) := if p.tipRow then (p.row,p.col) else (p.col,p.row)

theorem Stamps.removable (st : f.Stamps J E D) (r : f.Reads m s k σ J E D)
    (clock : (f.chart k σ).Clock f.time) {p : Pivot V}
    (hd : Named p ∈ D) (hn : Named p ∉ f.retained k D) :
    (f.chart k σ).Removable f.time p := by
  obtain ⟨t,a,first,hl,hr⟩ := (st.dummy _ hd).dummy (r.dummy _ hd).1 (r.dummy _ hd).2
  constructor
  · refine ⟨t,?_,?_⟩
    · cases e : p.tipRow <;> simp only [Named,e,ite_true,Bool.false_eq_true,ite_false] at first
      · cases first with
        | root h => exact .root (fun K hK both => h _ hK both.symm)
        | inner K h =>
          exact .inner K ⟨h.1,h.2.2.1,h.2.1,fun J hJ hx hy => h.2.2.2 J hJ hy hx⟩
      · exact first
    · cases e : p.tipRow <;> simp [Named,e] at hl hr <;> omega
  · intro H hH cross
    have low := clock.nonnegative H hH
    by_contra diff
    have hi : f.tick H < f.nextTick k H := by
      simp only [chart] at low diff
      omega
    refine hn (mem_filter.mpr ⟨hd,H,hH,hi,?_⟩)
    cases e : p.tipRow <;> simp [Named,e,Cross] at cross ⊢
    · exact fun h => cross h.symm
    · exact cross

end UMP.HI.Model.Frame
