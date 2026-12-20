import UMP.HIStampPivot
import UMP.HIReadGrow
import UMP.HIConstructGrow

/-!
# Degenerate discovery and the first new dummy

Compute both orientations of the immediate line from the concrete paths.
The instantaneous mask contains no old known vertex, so Step 4 has no
pending real or auxiliary endpoint to close from an earlier discovery.
-/

namespace UMP.HI.Config
open Model Model.Frame Finset

variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
    {c : Config V} {s : State V F} {E : Finset (V × V)} {k i j : ℕ}
    {u y : V} {d : Step2 V} {mask : V → Bool}

structure Lines (c : Config V) (E : Finset (V × V)) : Prop extends Originals c E where
  paired : c.Paired E
  flags : ∀ e ∈ E, c.real e.1 = true ∧ c.real e.2 = true
  distinct : ∀ y ∈ c.input, y ≠ c.mate y
  inv : ∀ y ∈ c.input, c.mate (c.mate y) = y

omit [Fintype V] [DecidableEq F] in
theorem Lines.allocated (p : c.Lines E) (sp : c.Space s) :
    Allocated s E (c.make s u y mask) := by
  have fresh (x) (hx : c.real x = true) : (c.make s u y mask).old x := by
    have ne : ∀ b, x ≠ c.reserve s.used b := by
      rintro b rfl
      simp [sp.dummy] at hx
    exact ⟨ne _,ne _⟩
  exact ⟨fun _ h => sp.old (.inr h),fun e he =>
    ⟨fresh _ (p.flags _ he).1,fresh _ (p.flags _ he).2⟩⟩

omit [DecidableEq F] in
theorem Growth.instant (g : c.Growth s k u y)
    (r : c.PivotData s (c.instant s k u y d) k d)
    (made : d = c.make s u y (c.pair y)) (hy : d.old y) (hz : d.old (c.mate y)) :
    Arrival (c.view (c.instant s k u y d)) k (cut d.inside d.bud) (c.mate y) y := by
  have here : d.inside y = true ∧ d.inside (c.mate y) = true := by
    simp [made,make,pair]
  have mass : Path.mass c.real [d.bud,d.tip] = 0 := by
    simp [Path.mass,r.extension.bud,r.extension.tip]
  have both : Path.mass c.real [y,c.mate y] = 2 ∧
      Path.mass c.real [c.mate y,y] = 2 := by simp [Path.mass,g.flags.1,g.flags.2]
  have ha := g.at_level
  unfold height Path.level at ha
  refine .immediate (State.in_cut.mpr ⟨here.2,hz.1⟩) (State.in_cut.mpr ⟨here.1,hy.1⟩) ?_ ?_
  · change Path.level c.real ((c.instant s k u y d).path (c.mate y)) = _
    simp only [Config.instant,State.join,lower,ite_true,Path.level,Path.mass_append,mass,both.1]
    omega
  · change Path.level c.real ((c.instant s k u y d).path y) = _
    simp only [Config.instant,State.join,lower,ite_eq_right g.diff,Option.isSome_some,
      and_self,ite_true,Path.level,Path.mass_append,mass,both.2]
    omega

theorem Growth.immediate_update (g : c.Growth s k u y) (st : c.Marked E s)
    (p : c.Lines E) (inv : c.mate (c.mate y) = y) (links : c.Connected s E)
    (sp : c.Space s) (ord : c.model.Ordered s s.A (c.tree s)) (bl : s.Blocks c.base)
    (r : c.PivotData s (c.instant s k u y d) k d) (made : d = c.make s u y (c.pair y)) :
    Update (c.view s) (c.view (c.instant s k u y d)) k c.roots.toFinset
      E s.dummy (c.instant s k u y d).dummy (cut d.inside d.bud) := by
  have fresh : Allocated s E d := by rw [made]; exact p.allocated sp
  have mask (x) (h : d.old x) : d.inside x = c.pair y x := by
    rw [made] at h ⊢
    exact make_old h
  have orig (x) (h : c.real x = true) : d.old x :=
    ⟨fun e => Bool.noConfusion ((e ▸ h : c.real d.bud = true).symm.trans r.extension.bud),
      fun e => Bool.noConfusion ((e ▸ h : c.real d.tip = true).symm.trans r.extension.tip)⟩
  have stay (x) (avoid : c.real x = true) (off : c.pair y x = false) (blank : (c.view s).Blank x) :
      (c.view (c.instant s k u y d)).Blank x ∧ x ∉ cut d.inside d.bud := by
    have old := orig _ avoid
    have out := (mask _ old).trans off
    have nk : s.known x ≠ true := blank.1
    have nl : s.labeled x ≠ true := blank.2
    have ne : x ≠ y ∧ x ≠ c.mate y := by simpa [pair] using off
    simp [Blank,view,tree,Config.instant,State.join,lower,prepare,State.pivot,nk,nl,off,
      old.1,old.2,ne.1,ne.2,State.in_cut,out]
  refine ⟨r.stamp_change ord bl fresh.active ?_,r.stamp_whole st links fresh rfl ?_ ?_,
    subset_insert _ _,?_,?_⟩
  · intro x old hx known
    have h := (State.in_cut.mp hx).1
    rw [mask _ old,g.off (.inr known)] at h
    contradiction
  · intro x hx
    have lab := (Stamps.roots st x (List.mem_toFinset.mpr hx)).1
    exact (mask x (r.extension.fresh _ lab)).trans (g.off (.inl lab))
  · intro e he
    rw [mask _ (fresh.real _ he).1,mask _ (fresh.real _ he).2]
    rcases p.paired.classify inv he with rfl|rfl|⟨ha,hb⟩
    · simp [pair]
    · simp [pair]
    · exact ha.trans hb.symm
  · intro e he hn
    obtain rfl := (mem_insert.mp he).resolve_right hn
    exact r.stamp_insert bl
  · intro e he left right
    have a := g.instant r made (orig _ g.flags.1) (orig _ g.flags.2)
    rcases p.paired.classify inv he with rfl|rfl|⟨h₁,h₂⟩
    · exact .inr (.inr a)
    · exact .inr (.inl a)
    · exact .inl ⟨(stay _ (p.flags _ he).1 h₁ left).1,stay _ (p.flags _ he).2 h₂ right⟩

end UMP.HI.Config
