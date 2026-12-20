import UMP.HIStampState

/-!
# Stamps at an ordinary Grow

All the level and first-cut requirements for an ordinary discovery
follow by evaluating prepare and lower. The input orientation is
independent of the orientation chosen by discovery.
-/

namespace UMP.HI.Config

open Model Model.Frame Finset

variable {V F : Type} [DecidableEq V] {c : Config V} {s t : State V F}
    {E : Finset (V × V)} {k : ℕ} {u y z : V} {H : Finset V}

structure Growth (c : Config V) (s : State V F) (k : ℕ) (u y : V) : Prop where
  new : (c.view s).Blank y ∧ (c.view s).Blank (c.mate y)
  diff : y ≠ c.mate y
  flags : c.real y = true ∧ c.real (c.mate y) = true
  at_level : c.height s u = k
  old : s.labeled u = true
  parent : ∀ x, s.known x = true → s.labeled (s.parent x) = true

def Paired (c : Config V) (E : Finset (V × V)) : Prop :=
  ∀ e ∈ E, c.mate e.1 = e.2 ∧ c.mate e.2 = e.1

theorem Paired.classify (pa : c.Paired E) (inv : c.mate (c.mate y) = y)
    {e} (he : e ∈ E) : e = (y,c.mate y) ∨ e = (c.mate y,y) ∨
      (c.pair y e.1 = false ∧ c.pair y e.2 = false) := by
  obtain ⟨a,b⟩ := pa e he
  by_cases hy : e.1 = y
  · exact .inl (Prod.ext hy (a.symm.trans (congrArg c.mate hy)))
  by_cases hz : e.2 = y
  · exact .inr (.inl (Prod.ext (b.symm.trans (congrArg c.mate hz)) hz))
  have hx : e.1 ≠ c.mate y := fun h => hz ((a.symm.trans (congrArg c.mate h)).trans inv)
  have hw : e.2 ≠ c.mate y := fun h => hy ((b.symm.trans (congrArg c.mate h)).trans inv)
  exact .inr (.inr (by simp [Config.pair,hy,hz,hx,hw]))

theorem Paired.discovery (pa : c.Paired E) (inv : c.mate (c.mate y) = y)
    (a : Arrival (c.view t) k H (c.mate y) y)
    (stay : ∀ x, c.pair y x = false → (c.view s).Blank x →
      (c.view t).Blank x ∧ x ∉ H) :
    ∀ e ∈ E, (c.view s).Blank e.1 → (c.view s).Blank e.2 →
      Discover (c.view t) k H e.1 e.2 := by
  intro e he b d
  rcases pa.classify inv he with rfl|rfl|⟨h₁,h₂⟩
  · exact .inr (.inr a)
  · exact .inr (.inl a)
  · exact .inl ⟨(stay _ h₁ b).1,stay _ h₂ d⟩

theorem Growth.off (g : c.Growth s k u y)
    (o : s.labeled z = true ∨ s.known z = true) : c.pair y z = false := by
  have n (x) (h : (c.view s).Blank x) : z ≠ x := by
    rintro rfl
    exact o.elim h.2 h.1
  simp [Config.pair,n _ g.new.1,n _ g.new.2]

omit [DecidableEq V] in
theorem Growth.length (g : c.Growth s k u y) :
    Path.level c.real (s.path u ++ [y,c.mate y]) = k+1 := by
  have m : Path.mass c.real [y,c.mate y] = 2 := by
    simp [Path.mass,g.flags.1,g.flags.2]
  have h := g.at_level
  unfold height Path.level at h
  rw [Path.level,Path.mass_append,m]
  omega

def plain (c : Config V) (s : State V F) (u y : V) :=
  c.lower (c.prepare s u y) (s.path u) y none

theorem Growth.stable (g : c.Growth s k u y) (hz : s.labeled z = true) :
    (c.plain s u y).labeled z = true ∧
    c.height (c.plain s u y) z = c.height s z := by
  have hn : z ≠ c.mate y := fun h => g.new.2.2 (h ▸ hz)
  simp [plain,lower,prepare,height,hz,hn]

theorem Growth.change (g : c.Growth s k u y) :
    Change (c.view s) (c.view (c.plain s u y)) k ∅ := by
  refine ⟨.inl ⟨rfl,rfl,rfl⟩,fun x hx => g.stable hx,?_,?_,?_⟩
  · simp
  · simp
  intro x _ known un
  have ho := g.off (z := x) (.inr known)
  have ne : x ≠ c.mate y := by
    intro eq
    exact g.new.2.1 (eq ▸ known)
  change s.known x = true at known
  change s.labeled x ≠ true at un
  have hp : (c.plain s u y).parent x = s.parent x := by simp [plain,lower,prepare,ho]
  refine ⟨by simp [view,tree,plain,lower,prepare,known],
    by simp [view,tree,plain,lower,prepare,un,ne],?_⟩
  change c.height (c.plain s u y) ((c.plain s u y).parent x) = _
  rw [hp]
  exact (g.stable (g.parent x known)).2

theorem Growth.arrival (g : c.Growth s k u y) :
    Arrival (c.view (c.plain s u y)) k ∅ (c.mate y) y := by
  have n : s.labeled y ≠ true := g.new.1.2
  apply Arrival.lower
  · simp
  · simp [view,tree,plain,lower]
  · simpa [view,tree,plain,lower] using g.length
  · simp [view,tree,plain,lower,prepare,Config.pair]
  · simp [view,tree,plain,lower,prepare,g.diff,n]
  · have hp : (c.plain s u y).parent y = u := by simp [plain,lower,prepare,Config.pair]
    change c.height (c.plain s u y) ((c.plain s u y).parent y) = _
    rw [hp]
    exact (g.stable g.old).2.trans g.at_level

theorem Growth.update (g : c.Growth s k u y) (pa : c.Paired E)
    (inv : c.mate (c.mate y) = y) :
    Update (c.view s) (c.view (c.plain s u y)) k c.roots.toFinset
      E s.dummy (c.plain s u y).dummy ∅ := by
  refine ⟨g.change,Whole.empty _ _ _,Subset.rfl,fun _ h n => (n h).elim,
    pa.discovery inv g.arrival ?_⟩
  intro x hx b
  have ne : x ≠ c.mate y := by
    intro e
    simp [Config.pair,e] at hx
  have a : s.known x ≠ true := b.1
  have l : s.labeled x ≠ true := b.2
  simp [Blank,view,tree,plain,lower,prepare,a,l,ne,hx]

end UMP.HI.Config
