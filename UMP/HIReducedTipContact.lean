import UMP.HIReducedTipBuds

/-! # Directed and undirected versions of the surviving contacts -/

namespace UMP.HI.Reverse
open Frozen Finset Model

variable {V F : Type} [Field F] {A B : V → V → F}
    {C : Finset (Finset V)} {D : Finset (V × V)} {P : Finset (V × V)}
    {ps : List (Pivot V)} {e : V × V} {H : Finset V}

theorem Protect.restrict (a : Protect C D A) (sub : P ⊆ D)
    (mask : ∀ x y, B x y ≠ 0 → A x y ≠ 0) : Protect C P B := by
  have kept (x y) (h : Adj B x y) : Adj A x y := h.imp (mask x y) (mask y x)
  exact ⟨fun x hx y hy => a.unique x (sub hx) y (sub hy),
    fun x hx y hy h => a.separate x (sub hx) y (sub hy) (kept _ _ h),
    fun H m x hx s y h => a.fence H m x (sub hx) s y (kept _ _ h)⟩

theorem Protect.exact (a : Protect C D A) (own : Adj A e.1 e.2)
    (m : H ∈ C) (he : e ∈ D) (inside : e.1 ∈ H)
    {z : V} (out : z ∉ H) : Adj A e.1 z ↔ z = e.2 :=
  ⟨fun hit => (a.fence H m e he inside z hit).resolve_left out,fun eq => eq.symm ▸ own⟩

theorem reverse_own (a : Pivot.Reverse A ps) {p : Pivot V} (hp : p ∈ ps) :
    Adj A (Frame.Named p).1 (Frame.Named p).2 := by
  have ne : A p.row p.col ≠ 0 := by
    induction ps with
    | nil => simp at hp
    | cons q ps ih =>
      rcases List.mem_cons.mp hp with rfl|mem
      · exact a.1
      · exact ih a.2.2 mem
  cases h : p.tipRow <;> simp [Frame.Named,h]
  · exact .inr ne
  · exact .inl ne

variable [DecidableEq V] {G : Chart V}

theorem reverse_tight (a : Pivot.Reverse A ps) (mem : e ∈ pairs ps)
    (tight : G.slack e = 0) : Adj (G.keepTight A) e.1 e.2 := by
  have swap : G.slack (e.2,e.1) = G.slack e := by
    simp only [Chart.slack,Chart.deadline,inside]
    rw [add_comm (G.level e.2) (G.level e.1)]
    simp only [and_comm]
  obtain ⟨p,hp,eq⟩ := mem_pairs.mp mem
  have own := reverse_own a hp
  rw [eq] at own
  simpa [Adj,Chart.keepTight,swap,tight] using own

theorem Protect.tight (a : Protect G.cuts D A) (sub : P ⊆ D) :
    Protect G.cuts P (G.keepTight A) := by
  apply a.restrict sub
  intro x y hit eq
  simp [Chart.keepTight,eq] at hit

end UMP.HI.Reverse
