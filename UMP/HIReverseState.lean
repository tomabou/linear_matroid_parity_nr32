import UMP.HIReversePush
import UMP.HIReverseFence
import UMP.HIConstructRun

/-!
# Numerical invariant of the executable search state

A tip is confined to its current complete block. This is enough to
protect its entire row or column through a later insertion. It also
works in the immediate-merger branch of discovery. The list of pivots
recovers the dummy set stored by the executable algorithm.
-/

namespace UMP.HI.Reverse
open Frozen Model Finset

variable {V F : Type} [DecidableEq V] [Field F] {O : Set V}
    {M : V → V → F} {s t : State V F} {ps : List (Pivot V)}
    {d : Step2 V} {base : V → Bool} {c : Config V}

structure Log (O : Set V) (M : V → V → F) (s : State V F) (ps : List (Pivot V)) : Prop where
  chain : Chain O M s.A ps
  built : Pivot.Built O O M s.A ps
  stored : s.dummy = pairs ps
  used : s.used = ps.length
  confined : ∀ p ∈ ps, ∀ y, Adj s.A (tip p) y → s.block (tip p) = s.block y

theorem Log.start (c : Config V) (M : V → V → F) : Log O M (c.start M) [] :=
  ⟨.start,.base,by simp [Config.start,pairs],rfl,by simp⟩

theorem Log.keep (h : Log O M s ps) (ha : t.A = s.A) (hd : t.dummy = s.dummy)
    (hu : t.used = s.used)
    (hb : ∀ x y, s.block x = s.block y → t.block x = t.block y) :
    Log O M t ps := by
  refine ⟨by rw [ha]; exact h.chain,by rw [ha]; exact h.built,hd.trans h.stored,
    hu.trans h.used,?_⟩
  intro p hp y he
  rw [ha] at he
  exact hb _ _ (h.confined p hp y he)

structure Check (O : Set V) (base : V → Bool) (s : State V F) (d : Step2 V) : Prop where
  valid : d.Valid base s.A
  reserve : ∀ x ∈ O, d.old x

/-- The numerical mask only needs to be constant on old coordinates
inside an existing block. The fresh positions are not yet in any block. -/
def Coherent (s : State V F) (d : Step2 V) :=
  ∀ x y, d.old x → d.old y → s.block x = s.block y → d.inside x = d.inside y

theorem Log.locality (h : Log O M s ps) (a : Check O base s d) (m : Coherent s d)
    {p : Pivot V} (hp : p ∈ ps) :
    d.old (tip p) ∧ ∀ y, Adj s.A (tip p) y → d.inside (tip p) = d.inside y := by
  obtain ⟨ha,hb⟩ := h.chain.fresh a.valid p hp
  have ht : d.old (tip p) := by unfold tip; split <;> assumption
  exact ⟨ht,fun y he => m _ _ ht (a.valid.old_of_adj he.symm) (h.confined p hp y he)⟩

theorem Log.protected (h : Log O M s ps) (a : Check O base s d) (m : Coherent s d)
    {p : Pivot V} (hp : p ∈ ps) : d.copy.Protected s.A p := by
  have q := (h.locality a m hp).2
  cases ht : p.tipRow <;> simp [tip,ht] at q <;> simp [Insertion.Protected,Step2.copy,ht]
  · exact fun i hi => Classical.byContradiction fun hn => hi (q i (.inr hn)).symm
  · exact fun j hj => Classical.byContradiction fun hn => hj (q j (.inl hn))

theorem Log.pivot (h : Log O M s ps) (a : Check O base s d) (m : Coherent s d)
    (ha : t.A = d.after s.A) (hd : t.dummy = insert (d.tip,d.bud) s.dummy)
    (hu : t.used = s.used+1)
    (hb : ∀ x, t.block x = if d.inside x then d.bud else s.block x) :
    Log O M t (d.pivot :: ps) := by
  constructor
  · rw [ha]
    exact .add d h.chain a.valid a.reserve
  · rw [ha]
    refine .add d.copy d.pivot h.built a.valid.ins rfl ?_ ?_ ?_ ?_
    · exact fun hx => (a.reserve _ hx).row rfl
    · exact fun hx => (a.reserve _ hx).col rfl
    · intro p hp
      obtain ⟨hr,hc⟩ := h.chain.fresh a.valid p hp
      exact ⟨hr.row,hc.col⟩
    · exact fun _ hp => h.protected a m hp
  · have e : Frame.Named d.pivot = (d.tip,d.bud) := by
      cases u : d.tipRow <;> simp [Frame.Named,Step2.pivot,u]
    rw [hd,h.stored]
    simp [pairs,e]
  · rw [hu,h.used,List.length_cons]
  · intro p hp y he
    rw [ha] at he
    rw [hb,hb]
    rcases List.mem_cons.mp hp with rfl|hp
    · rw [tip_pivot] at he ⊢
      have hy := Bool.eq_true_of_not_eq_false (fun ho => a.valid.no_tip ho he)
      simp [a.valid.t,hy]
    · obtain ⟨old,q⟩ := h.locality a m hp
      have edge := (a.valid.unchanged old q).mp he
      rw [q y edge,h.confined p hp y edge]

/-- A fresh input pair must not cut through an already registered block. -/
def Whole (s : State V F) (mask : V → Bool) :=
  ∀ x y, s.block x = s.block y → mask x = mask y

omit [Field F] in
theorem coherent_make {mask : V → Bool} {x y : V} (h : Whole s mask) :
    Coherent s (c.make s x y mask) := by
  intro i j hi hj e
  have oi : i ≠ c.reserve s.used (!c.base x) ∧ i ≠ c.reserve s.used (c.base x) := hi
  have oj : j ≠ c.reserve s.used (!c.base x) ∧ j ≠ c.reserve s.used (c.base x) := hj
  apply Bool.eq_iff_iff.mpr
  simp [Config.make,oi.1,oi.2,oj.1,oj.2,h _ _ e]

end UMP.HI.Reverse
