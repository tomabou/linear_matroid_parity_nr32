import UMP.HIConstructBridge

/-!
# Last shared block, existence and separation

Shared roots imply success of both searches in Step 1. On simple
paths the computed suffixes avoid the selected common block. This
provides the outside condition, and consequently block separation
for every old vertex in the insertion branch.
-/

namespace UMP.HI

variable {V F : Type} [DecidableEq V] {s : State V F} {f : Fork V}
  {x y g : V} {c : Config V}

omit [DecidableEq V] in
theorem lastHit_some {p : List V} {test : V → Bool} {x : V}
    (mem : x ∈ p) (yes : test x = true) : ∃ z, lastHit p test = some z := by
  have ok : (lastHit p test).isSome = true :=
    List.find?_isSome.mpr ⟨x,List.mem_reverse.mpr mem,yes⟩
  exact Option.isSome_iff_exists.mp ok

theorem State.fork_some (root : (s.path x).head? = (s.path y).head?)
    (nonempty : s.path x ≠ []) : ∃ f, s.fork x y = some f := by
  have meet : ∃ u, lastHit (s.path x) (fun z => s.meets z y) = some u := by
    cases eq : s.path x with
    | nil => contradiction
    | cons z p =>
      rw [eq] at root
      refine lastHit_some (List.mem_cons_self (a := z)) ?_
      exact List.any_eq_true.mpr ⟨z,List.mem_of_mem_head? root.symm,by simp⟩
  obtain ⟨u,hu⟩ := meet
  obtain ⟨v,hv,e⟩ := List.any_eq_true.mp (show s.meets u y = true from (lastHit_spec hu).1)
  obtain ⟨w,hw⟩ := lastHit_some (test := fun z => s.block z == s.block u) hv
    (beq_iff_eq.mpr (beq_iff_eq.mp e).symm)
  simp [fork,hu,hw]

theorem suffix_of_simple {a b : List V} (h : (a ++ x :: b).Nodup) :
    suffix (a ++ x :: b) x = b := by
  apply suffix_split
  intro mem
  exact (List.nodup_append.mp h).2.2 x mem x List.mem_cons_self rfl

theorem State.fork_away (found : s.fork x y = some f) (p : (s.path x).Nodup)
    (q : (s.path y).Nodup) (eq : f.left = f.right) : f.inside s f.left = false := by
  obtain ⟨e,⟨a,b,pa,miss⟩,⟨r,t,pr,avoid⟩,hi,lo⟩ := s.fork_spec found
  rw [pa] at p hi
  rw [pr] at q lo
  rw [suffix_of_simple p] at hi
  rw [suffix_of_simple q] at lo
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨z,hz,ez⟩ := List.any_eq_true.mp bad
  change (s.block f.left == s.block z) = true at ez
  simp only [Fork.seeds,ite_eq_left eq,Fork.arms,hi,lo,List.mem_append] at hz
  rcases hz with hz|hz
  · have shared : s.meets z y = true := by
      refine List.any_eq_true.mpr ⟨f.right,?_,beq_iff_eq.mpr ((beq_iff_eq.mp ez).symm.trans e)⟩
      rw [pr]
      exact List.mem_append_right _ List.mem_cons_self
    exact Bool.noConfusion (shared.symm.trans (miss z hz))
  · exact Bool.noConfusion ((avoid z hz).symm.trans (beq_iff_eq.mpr (beq_iff_eq.mp ez).symm))

namespace Config

variable [Field F] [Fintype V] [DecidableEq F]

/-- These old-tree facts are needed only when the two selected
vertices coincide. The ancestry comparison uses the old total order. -/
structure Common (c : Config V) (s : State V F) (f : Fork V) : Prop where
  root : s.labeled f.left = true
  ancestor : ∀ z, f.inside s z = true → c.rank s f.left ≤ c.rank s (s.parent z)
  cross : ∀ z, s.labeled z = true → (s.path z).any (f.inside s) = true →
    s.path z = s.path f.left ++ suffix (s.path z) f.left
  entry : ∀ z, f.inside s z = true → s.labeled z = false → z ∈ f.arms
  edge : ∀ g, f.high.head? = some g → Adj s.A f.left g

/-- A simple labeled path stays within the known search tree.
In particular it cannot already contain either reserved slot. -/
structure Simple (c : Config V) (s : State V F) : Prop where
  bounded : Bounded s
  nd : ∀ z, s.labeled z = true → (s.path z).Nodup
  nonempty : ∀ z, s.labeled z = true → s.path z ≠ []
  lives : ∀ z, s.labeled z = true → ∀ a ∈ s.path z, s.labeled a = true ∨ s.known a = true

theorem Common.attach (m : c.Common s f) (sp : c.Space s) (simp : c.Simple s)
    (r : c.Route s x y f) (eq : f.left = f.right) (no : f.inside s f.left = false) :
    ∃ g, c.NewArm s f g := by
  have succ : ∃ g, f.high.head? = some g := by
    have h := r.high_of_joint eq
    cases he : f.high with
    | nil => simp [he] at h
    | cons g tail => exact ⟨g,rfl⟩
  obtain ⟨g,hg⟩ := succ
  refine ⟨g,eq,hg,?_,?_,m.edge g hg,m.entry,no⟩
  · refine ⟨simp.bounded,m.root,fun z hz => sp.old (.inl hz),sp.dummy _,sp.dummy _,?_⟩
    intro z hz test
    apply m.cross z hz
    obtain ⟨v,hv,h⟩ := List.any_eq_true.mp test
    exact List.any_eq_true.mpr ⟨v,hv,(make_old (sp.old (simp.lives z hz _ hv))).symm.trans h⟩
  · refine ⟨m.root,?_,?_⟩
    · intro z old inside
      rw [make_old old] at inside
      exact ⟨r.known _ inside,m.ancestor _ inside⟩
    · intro z old inside
      rw [make_old old] at inside
      change (s.block z != s.block f.left) = true
      exact bne_iff_ne.mpr fun e =>
        Bool.noConfusion (inside.symm.trans ((f.whole s e).trans no))

/-- The executable edge guard supplies the roots. The only fork
hypotheses describe successful splits of the existing paths. -/
theorem Simple.geometry (simp : c.Simple s) (sp : c.Space s)
    (hx : s.labeled x = true) (hy : s.labeled y = true)
    (same : c.model.sameRoot s x y = true)
    (shape : ∀ f, s.fork x y = some f →
      c.Route s x y f ∧ (f.left = f.right → c.Common s f)) :
    c.Geometry s x y := by
  obtain ⟨f,hf⟩ := State.fork_some (s := s) (x := x) (y := y)
    (beq_iff_eq.mp same) (simp.nonempty x hx)
  obtain ⟨r,m⟩ := shape f hf
  exact ⟨f,hf,r,fun eq => (m eq).attach sp simp r eq
    (State.fork_away hf (simp.nd x hx) (simp.nd y hy) eq)⟩

end Config
end UMP.HI
