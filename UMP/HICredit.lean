import UMP.HIInputBlocks

/-!
# Strict loss of one original block per successful HI mutation

Grow joins two previously untouched endpoints. In Blossom the two
tested vertices are in represented blocks, including the case where
the common block lends its bud and no reservation is made.
-/

namespace UMP.HI.Config
variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {k h i j : ℕ} {u x y : V} {f : Fork V}

theorem read_preserves (r : c.model.Readout s t s.A c.base s.vl) :
    ∀ u v, s.block u = s.block v → t.block u = t.block v := by
  intro u v e
  by_contra bad
  exact bne_iff_ne.mp (r.apart _ _ (bne_iff_ne.mpr bad)) e

theorem Credit.grow (a : c.Credit s) (core : c.Core s) (sp : c.Space s)
    (inp : (c.model (F := F)).input j = some y) (un : c.model.unseen s y = true)
    (ne : c.mate y ≠ y) (flag : Bool) :
    let t := c.discover s k u y flag
    c.Credit t ∧ (c.inputBlocks t).card < (c.inputBlocks s).card := by
  obtain ⟨p,hm,_⟩ := core.virgin inp un
  have sep : s.block y ≠ s.block (c.mate y) :=
    fun e => ne (core.single y (p.fresh _ (.inl rfl)).1 _ e.symm)
  refine a.merge (read_preserves (core.grow_read sp p flag))
    (original_block (List.mem_of_getElem? inp)) (original_block hm) sep ?_ ?_ ?_
  · cases flag
    · simp [discover,lower,prepare,pair]
    · simp [discover,instant,State.join,make,pair]
  · intro z hz
    cases flag
    · change (s.known z || c.pair y z) = true at hz
      refine (Bool.or_eq_true_iff.mp hz).imp_right ?_
      intro h
      simp [discover,lower,prepare,h,show c.pair y y = true by simp [pair]]
    · let d := c.make s u y (c.pair y)
      change (s.known z || c.pair y z || z == d.bud || z == d.tip) = true at hz
      by_cases old : s.known z = true
      · exact .inl old
      have inside : d.inside z = true := by
        simp only [d,make,Bool.or_eq_true] at hz ⊢
        tauto
      have along : d.inside y = true := by simp [d,make,pair]
      exact .inr (State.joined _ _ _ _ _ inside along)
  · cases flag
    · exact Nat.le_succ _
    · exact le_rfl

theorem Credit.blossom (a : c.Credit s) (core : c.Core s) (sp : c.Space s)
    (shape : c.Geometry s x y)
    (high : c.model.vl s h i = some x)
    (hit : c.model.edge s x y = true)
    (sep : c.model.separate s x y = true) (k : ℕ) :
    let t := c.merge s k x y
    c.Credit t ∧ (c.inputBlocks t).card < (c.inputBlocks s).card := by
  obtain ⟨f,found,r,branch⟩ := shape.found
  have ne : s.block x ≠ s.block y := bne_iff_ne.mp sep
  have hx := a.represented x (r.known _ r.left)
  dsimp only
  by_cases eq : f.left = f.right
  · obtain ⟨g,m⟩ := branch eq
    have ry := f.contains s (List.mem_append_right _ (m.low core r high hit))
    have hy := a.represented y (r.known _ ry)
    rw [m.merge found]
    refine a.merge (read_preserves (core.insert_read sp g)) hx hy ne
      (State.joined _ _ _ _ _ (m.inside r.left) (m.inside ry)) ?_ le_rfl
    intro z hz
    let d := c.step s f g
    change (s.known z || z == d.bud || z == d.tip) = true at hz
    by_cases old : s.known z = true
    · exact .inl old
    have inside : d.inside z = true := by
      simp only [d,make,Bool.or_eq_true] at hz ⊢
      tauto
    exact .inr (State.joined _ _ _ _ _ inside (m.inside r.left))
  · have ry := r.right (s.fork_spec found).1 eq
    have hy := a.represented y (r.known _ ry)
    rw [reuse_eq eq found]
    refine a.merge ?_ hx hy ne (State.joined _ _ _ _ _ r.left ry)
      (fun _ h => .inl h) (Nat.le_succ _)
    intro u v e
    simp only [reuse,State.join,State.install,f.whole s e,e]

end UMP.HI.Config
