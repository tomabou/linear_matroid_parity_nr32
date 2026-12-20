import UMP.HIStampNames

/-!
# Updating the current names

The two first-discovery operations coalesce the new real line.
The two ordinary merger operations preserve all previously assigned
blocks. These are direct consequences of the concrete registration.
-/

namespace UMP.HI.Config
open Model Finset

variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {E : Finset (V × V)} {k i j : ℕ}
    {x y u g : V} {f : Fork V} {d : Step2 V}

theorem Roster.discovered (n : c.Roster E s) (a : c.Lines E)
    (aux : c.Auxiliary t) (v : c.Virgin s y) (inv : c.mate (c.mate y) = y)
    (keep : ∀ z, s.labeled z = true → t.labeled z = true)
    (outside : ∀ z, c.real z = true ∨ s.labeled z = true →
      c.pair y z = false → t.known z = s.known z)
    (coalesce : t.block y = t.block (c.mate y))
    (same : ∀ x y, s.block x = s.block y → t.block x = t.block y) :
    c.Roster E t := by
  refine ⟨aux,?_,?_⟩
  · intro z hz
    obtain ⟨nk,l⟩ := n.root z hz
    obtain ⟨b,m⟩ := v.away (.inl l)
    exact ⟨(outside z (.inr l) (by simp [pair,b,m])).trans nk,keep _ l⟩
  · intro e he h
    rcases a.paired.classify inv he with rfl|rfl|⟨u,w⟩
    · exact coalesce
    · exact coalesce.symm
    · rw [outside _ (.inl (a.flags e he).1) u,outside _ (.inl (a.flags e he).2) w] at h
      exact same _ _ (n.real _ he h)

omit [Fintype V] [DecidableEq F] in
theorem Space.originals (sp : c.Space s) {mask : V → Bool}
    (h : c.real x = true ∨ s.labeled x = true) : (c.make s u y mask).old x := by
  rcases h with h|h
  · have n : ∀ b, x ≠ c.reserve s.used b := by
      rintro b rfl
      simp [sp.dummy] at h
    exact ⟨n _,n _⟩
  · exact sp.old (.inl h)

theorem Roster.grow (n : c.Roster E s) (a : c.Lines E)
    (core : c.Local s) (sp : c.Space s)
    (high : c.model.vl s k i = some x) (input : (c.model (F := F)).input j = some y)
    (free : c.model.unseen s y = true) (edge : c.model.edge s x y = true) :
    c.Roster E (c.discover s k x y (c.model.edge s x (c.mate y))) := by
  have inv := a.inv y (List.mem_of_getElem? input)
  obtain ⟨v,_,side,_⟩ := core.virgin input free
  have old := (core.ord.slots _ _ _ high).1
  cases eq : c.model.edge s x (c.mate y) with
  | false =>
    have same : ∀ z w, s.block z = s.block w →
        (c.plain s x y).block z = (c.plain s x y).block w := (core.line v side).preserve x
    change c.Roster E (c.plain s x y)
    refine n.discovered a (n.aux.copy rfl ?_ same n.aux.stored) v inv ?_ ?_ ?_ same
    · intro z hz
      simp [plain,lower,prepare,hz]
    · intro z hz
      simp [plain,lower,prepare,hz]
    · intro z _ off
      simp [plain,lower,prepare,off]
    · simp [plain,lower,prepare,pair]
  | true =>
    let d := c.make s x y (c.pair y)
    let t := c.instant s k x y d
    have r : c.PivotData s t k d :=
      immediate_data core sp v rfl old (edge_iff.mp edge) (edge_iff.mp eq)
    have aux : c.Auxiliary t :=
      n.aux.pivot r (fun _ h => sp.old (.inr h)) rfl
        (by simp [t,instant,State.join,lower,State.pivot]) (fun _ => ⟨rfl,rfl⟩)
    change c.Roster E t
    refine n.discovered a aux v inv r.register.keep ?_ ?_
      (fun _ _ e => Classical.byContradiction fun ne => r.register.apart ne e)
    · intro z hz off
      have o : d.old z := sp.originals hz
      exact (r.external z ((make_old o).trans off)).1
    · have b : d.inside y = true := by simp [d,make,pair]
      have m : d.inside (c.mate y) = true := by simp [d,make,pair]
      exact (r.register.rewrite b).trans (r.register.rewrite m).symm

theorem Roster.insert_arm (n : c.Roster E s) (a : c.Lines E)
    (core : c.Local s) (sp : c.Space s) (r : c.Route s x y f) (m : c.NewArm s f g)
    (retired : ∀ z, s.retired z = true → s.labeled z = true) :
    c.Roster E (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let t := c.insertArm s k x y f d
  have data : c.PivotData s t k d := m.pivot_data core sp r retired
  have aux : c.Auxiliary t :=
    n.aux.pivot data (fun _ h => sp.old (.inr h)) rfl
      (by simp [t,insertArm,State.join,State.install,State.pivot]) (fun _ => ⟨rfl,rfl⟩)
  refine n.joined aux data.register ?_ a
  intro z hz
  have old : d.old z := sp.originals hz
  change (s.known z || z == d.bud || z == d.tip) = _
  rw [beq_eq_false_iff_ne.mpr old.1,beq_eq_false_iff_ne.mpr old.2]
  simp

omit [DecidableEq F] [Field F] in
theorem Roster.reuse (n : c.Roster E s) (a : c.Lines E) (ih : Inherit s f)
    (named : (s.tip f.left,s.bud f.left) ∈ s.dummy) :
    c.Roster E (c.reuse s k x y f) := by
  let t := c.reuse s k x y f
  have r := ih.register c k x y
  have names (z) : t.tip z ≠ t.bud z → (t.tip z,t.bud z) ∈ s.dummy := by
    change (if f.inside s z then s.tip f.left else s.tip z) ≠
      (if f.inside s z then s.bud f.left else s.bud z) → _
    simp only [t,Config.reuse,State.join]
    split
    · exact fun _ => named
    · exact n.aux.stored z
  have aux := n.aux.copy (t := t) rfl (fun _ h => h)
    (fun _ _ e => Classical.byContradiction fun ne => r.apart ne e) names
  exact n.joined aux r (fun _ _ => rfl) a

end UMP.HI.Config
