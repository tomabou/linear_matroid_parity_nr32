import UMP.HIReverseChart

/-!
# Disjoint names for the surviving exchange

Disjointness is derived from the pre-pivot isolation tests and the
persistence of nonempty rows and columns. It is preserved when only
some pairs are retained. The compact chart thus embeds in the actual
vertex set, including both ends of every retained pair.
-/

namespace UMP.HI.Reverse
open Dictionary Frozen

variable {V F : Type} {n r : ℕ} {ps : List (Pivot V)}
   {E : Origin n r → V} {O : Set V}

def endpoint (p : Pivot V) (a : Bool) : V :=
  if a = !p.tipRow then p.row else p.col

structure Separate (O : Set V) (ps : List (Pivot V)) : Prop where
  reserved : ∀ p ∈ ps, ∀ a, endpoint p a ∉ O
  both : ∀ p ∈ ps, Function.Injective (endpoint p)
  apart : ps.Pairwise (fun p q => ∀ a b, endpoint p a ≠ endpoint q b)

theorem Separate.kept (h : Separate O ps) (del : Pivot V → Bool) :
    Separate O (kept ps del) :=
  ⟨fun _ hp => h.reserved _ (List.mem_filter.mp hp).1,
    fun _ hp => h.both _ (List.mem_filter.mp hp).1,h.apart.filter _⟩

theorem Separate.inj (h : Separate O ps) {i j : Fin ps.length} {a b : Bool}
    (he : endpoint (ps.get i) a = endpoint (ps.get j) b) : i = j ∧ a = b := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (List.pairwise_iff_get.mp h.apart i j lt a b he).elim
  · subst j
    exact ⟨rfl,h.both _ (ps.get_mem i) he⟩
  · exact (List.pairwise_iff_get.mp h.apart j i gt b a he.symm).elim

theorem Separate.names (h : Separate (Set.range E) ps) (hE : Function.Injective E) :
    Function.Injective (names E ps) := by
  have ne (i : Fin ps.length) (a : Bool) (x : Origin n r) :
      endpoint (ps.get i) a ≠ E x :=
    fun he => h.reserved _ (ps.get_mem i) a ⟨x,he.symm⟩
  rintro (a|a|⟨i,u⟩) (b|b|⟨j,v⟩) he
  · exact congrArg Sum.inl (Sum.inl.inj (hE he))
  · cases hE he
  · exact (ne j v (.inl a) he.symm).elim
  · cases hE he
  · exact congrArg _ (congrArg Sum.inl (Sum.inr.inj (hE he)))
  · exact (ne j v (.inr a) he.symm).elim
  · exact (ne i u (.inl b) he).elim
  · exact (ne i u (.inr b) he).elim
  · obtain ⟨rfl,rfl⟩ := h.inj (i := i) (j := j) (a := u) (b := v) he
    rfl

variable [Field F] [DecidableEq V] {M B : V → V → F}

theorem Chain.separate (tr : Chain O M B ps) : Separate O ps := by
  induction tr with
  | start => exact ⟨by simp,by simp,by simp⟩
  | @add B ps base d prior valid reserve ih =>
    have dist : d.pivot.row ≠ d.pivot.col := by
      intro eq
      exact Bool.noConfusion (valid.row.symm.trans ((congrArg base eq).trans valid.col))
    constructor
    · intro p hp a
      rcases List.mem_cons.mp hp with rfl | hp
      · intro hm
        have ho := reserve _ hm
        unfold endpoint at ho
        split at ho
        · exact ho.row rfl
        · exact ho.col rfl
      · exact ih.reserved _ hp a
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · intro a b
        cases a <;> cases b <;> cases hu : d.pivot.tipRow <;>
          simp [endpoint,hu,dist,Ne.symm dist]
      · exact ih.both _ hp
    · refine List.pairwise_cons.mpr ⟨?_,ih.apart⟩
      intro q hq a b
      obtain ⟨hr,hc⟩ := prior.fresh valid q hq
      have hx : d.old (endpoint q b) := by unfold endpoint; split <;> assumption
      unfold endpoint
      split
      · exact Ne.symm hx.row
      · exact Ne.symm hx.col

theorem Chain.names_injective (tr : Chain (Set.range E) M B ps) (hE : Function.Injective E)
    (del : Pivot V → Bool) : Function.Injective (names E (kept ps del)) :=
  (tr.separate.kept del).names hE

end UMP.HI.Reverse
