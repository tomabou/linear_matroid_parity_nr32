import UMP.HIReverse

/-!
# Preserving tip contacts through actual Schur elimination

The numerical rule alone suffices. A new contact from a tip must have
passed through the removed bud and out through the removed tip. This
argument does not require a nonzero pivot or a particular pivot order.
The separate determinant results use the genuine reverse order.
-/

namespace UMP.HI.Reverse
open Frozen Model Finset

variable {V F : Type} [Field F] {A : V → V → F} {C : Finset (Finset V)}
    {D : Finset (V × V)} {p : Pivot V} {e : V × V}

structure Protect (C : Finset (Finset V)) (D : Finset (V × V)) (A : V → V → F) : Prop where
  unique : ∀ e ∈ D, ∀ f ∈ D, e.2 = f.2 → e = f
  separate : ∀ e ∈ D, ∀ f ∈ D, ¬Adj A e.1 f.1
  fence : ∀ H ∈ C, ∀ e ∈ D, e.1 ∈ H →
    ∀ y, Adj A e.1 y → y ∈ H ∨ y = e.2

private theorem new_edge {x y : V} (old : A x y = 0) (h : p.eliminate A x y ≠ 0) :
    A x p.col ≠ 0 ∧ A p.row y ≠ 0 :=
  ⟨fun eq => h (by simp [Pivot.eliminate,old,eq]),
   fun eq => h (by simp [Pivot.eliminate,old,eq])⟩

theorem Protect.reroute (a : Protect C D A) (hp : Frame.Named p ∈ D) (he : e ∈ D)
    {z : V} (m : Adj (p.eliminate A) e.1 z) :
    Adj A e.1 z ∨ (Adj A e.1 (Frame.Named p).2 ∧ Adj A (Frame.Named p).1 z) := by
  by_cases ne : Adj A e.1 z
  · exact .inl ne
  right
  have n := a.separate e he _ hp
  have f : A e.1 z = 0 := by_contra fun h => ne (.inl h)
  have g : A z e.1 = 0 := by_contra fun h => ne (.inr h)
  cases s : p.tipRow <;> simp [Frame.Named,s] at n ⊢
  · rcases m with hit|hit
    · exact (n (.inl (new_edge f hit).1)).elim
    · obtain ⟨a,b⟩ := new_edge g hit
      exact ⟨.inr b,.inr a⟩
  · rcases m with hit|hit
    · obtain ⟨a,b⟩ := new_edge f hit
      exact ⟨.inl a,.inl b⟩
    · exact (n (.inr (new_edge g hit).2)).elim

theorem Protect.eliminate (a : Protect C D A) (hp : Frame.Named p ∈ D)
    (closed : ∀ H ∈ C, (Frame.Named p).1 ∈ H ↔ (Frame.Named p).2 ∈ H) :
    Protect C D (p.eliminate A) := by
  refine ⟨a.unique,?_,?_⟩
  · intro e he f hf m
    rcases a.reroute hp he m with edge | ⟨_,edge⟩
    · exact a.separate e he f hf edge
    · exact a.separate _ hp f hf edge
  · intro H m e he inside z hit
    rcases a.reroute hp he hit with old | ⟨left,right⟩
    · exact a.fence H m e he inside z old
    rcases a.fence H m e he inside _ left with bud|same
    · rcases a.fence H m _ hp ((closed H m).mpr bud) _ right with new|eq
      · exact .inl new
      · exact .inl (eq.symm ▸ bud)
    · rw [a.unique _ hp e he same] at right
      exact a.fence H m e he inside z right

theorem Protect.run (a : Protect C D A) {ps : List (Pivot V)}
    (good : ∀ p ∈ ps, Frame.Named p ∈ D ∧
      ∀ H ∈ C, (Frame.Named p).1 ∈ H ↔ (Frame.Named p).2 ∈ H) :
    Protect C D (Pivot.run A ps) := by
  induction ps generalizing A with
  | nil => exact a
  | cons p ps ih =>
    obtain ⟨hp,closed⟩ := good p List.mem_cons_self
    exact ih (a.eliminate hp closed) (fun q hq => good q (List.mem_cons_of_mem _ hq))

theorem Protect.internal (a : Protect C D A) {H : Finset V} (m : H ∈ C)
    (he : e ∈ D) (inside : e.1 ∈ H) (bud : e.2 ∈ H) {y : V} (out : y ∉ H) :
    A e.1 y = 0 ∧ A y e.1 = 0 := by
  have no : ¬Adj A e.1 y := by
    intro hit
    rcases a.fence H m e he inside y hit with mem|eq
    · exact out mem
    · exact out (eq.symm ▸ bud)
  exact ⟨by_contra fun h => no (.inl h),by_contra fun h => no (.inr h)⟩

variable [DecidableEq V] {O : Set V} {M : V → V → F}
    {t : State V F} {ps : List (Pivot V)} {c : Config V} {j : ℕ}

omit [Field F] in
theorem retained_iff_positive :
    e ∈ (c.view t).retained j t.dummy ↔
      e ∈ t.dummy ∧ ∃ H ∈ (c.frozen t j).positivePart.cuts, Cross H e := by
  rw [Frame.retained,mem_filter]
  constructor
  · rintro ⟨he,H,hH,hpos,cross⟩
    exact ⟨he,H,mem_filter.mpr ⟨hH,by
      simp only [Config.frozen,Frame.chart]; omega⟩,cross⟩
  · rintro ⟨he,H,hH,cross⟩
    obtain ⟨m,pos⟩ := mem_filter.mp hH
    exact ⟨he,H,m,by simp only [Config.frozen,Frame.chart] at pos; omega,cross⟩

theorem Log.reduced_protect (log : Log O M t ps)
    (a : Protect (c.frozen t j).positivePart.cuts t.dummy t.A) :
    Protect (c.frozen t j).positivePart.cuts t.dummy (reduced c t j ps) := by
  apply a.run
  intro p hp
  obtain ⟨mem,gone⟩ := List.mem_filter.mp hp
  have ins := log.mem p mem
  refine ⟨ins,?_⟩
  intro H hH
  by_contra split
  have keep := retained_iff_positive.mpr ⟨ins,H,hH,split⟩
  simp [Config.dropPivot,keep] at gone

end UMP.HI.Reverse
