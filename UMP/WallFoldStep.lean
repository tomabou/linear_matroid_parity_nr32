import UMP.WallFoldRun

/-! # Successive physical grades via port representatives -/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeBasis TreeTransfer TreeTransfer.Twins Beta HubCut
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {K : Type} [DecidableEq K]
    {M : Matrix (Position m) (Position m) F} {a g : Position m → ℕ} {h p f top : ℕ}

open UMP.Shell.Chain.Probe.Sweep.Fold
variable {key : Position m → K}

def foldLive (M : Matrix (Position m) (Position m) F) (g : Position m → ℕ) (h p : ℕ)
    (left : ℕ → List (Links (Fin m))) (f : ℕ) :=
  let b := 2*h+1-(f+1)
  flags M g b (left (b-p))

def foldStep (key : Position m → K) (M : Matrix (Position m) (Position m) F)
    (g : Position m → ℕ) (h p : ℕ) (left : ℕ → List (Links (Fin m))) (f : ℕ)
    (l : LayerEdges m) :=
  let live := foldLive M g h p left f
  Fold.run key (rowKey key (allowed g h f) live) (panel M g h f) live l

omit [DecidableEq F] in
theorem foldStep_row (same : ∀ u v, key u = key v → ∀ z, M u z = M v z ∧ M z u = M z v)
    (live : Position m → Bool) (u : Position m) :
    let rk := rowKey key (allowed g h f) live
    panel M g h f (pick rk (tag rk u)) = panel M g h f u := by
  intro rk
  let v := pick rk (tag rk u)
  have eq : rk v = rk u := pick_val rk _
  have hit := Prod.mk.inj eq
  have gate := (Prod.mk.inj hit.2).1
  have test : (g v = f+1 ∧ g (swap v) = 2*h+1-f) ↔
      (g u = f+1 ∧ g (swap u) = 2*h+1-f) := by simpa only [allowed,decide_eq_decide] using gate
  change panel M g h f v = _
  simp only [panel,test]
  split
  · funext x
    exact (same _ _ hit.1 x).1
  · rfl

omit [DecidableEq F] in
theorem foldStep_col (same : ∀ u v, key u = key v → ∀ z, M u z = M v z ∧ M z u = M z v)
    (u v : Position m) :
    panel M g h f u (pick key (tag key v)) = panel M g h f u v := by
  unfold panel
  split
  · exact (same _ v (pick_val key (tag key v)) _).2
  · rfl

theorem foldStep_spec (L : Layout a swap (anchor _) (test _) h p top)
    (tight : Complementary (2*h+1) a M)
    (agree : ∀ x, x ≠ test _ → g x = a x) (gs : g (test _) ≤ h) (as : a (test _) ≤ h)
    (row : ∀ x, M (test _) x = 0) (col : ∀ x, M x (test _) = 0)
    (same : ∀ u v, key u = key v → ∀ z, M u z = M v z ∧ M z u = M z v)
    (high : h < f) (cap : f+1 ≤ top) (l : LayerEdges m)
    (prior : Preserves (marks M a h p f) (tree l) (tails M a h f)) :
    let o := foldStep key M g h p (leftRows M g p) f l
    Preserves (marks M a h p (f+1)) (tree (Twins.pairs o.2.2)) (tails M a h (f+1)) ∧
    ∀ z ∈ oriented o.2.2, tree l z.x z.y ∧ minor M (swap z.i) (swap z.j) z.x z.y ≠ 0 := by
  let live := foldLive M g h p (leftRows M g p) f
  let rk := rowKey key (allowed g h f) live
  have on : live = active M a h p (f+1) := by
    funext x
    rw [active,← same_rows agree row col]
    rfl
  have mask : label F live = marks M a h p (f+1) := by rw [on]; rfl
  have mark (u : Position m) : live (pick rk (tag rk u)) = live u :=
    (Prod.mk.inj (Prod.mk.inj (show rk (pick rk (tag rk u)) = rk u from pick_val rk _)).2).2
  have corr (u : Position m) : Live (marks M a h p f) u ↔
      UMP.Connect.Live (Beta.restrict (panel M g h f) id (label F live)) u := by
    rw [mask,same_panel agree gs as high.le]
    exact aligned L tight high cap u
  obtain ⟨kept,_,_,_,valid⟩ := Fold.run_spec key rk (panel M g h f) live l
    (foldStep_row same live) (foldStep_col same) mark corr prior (fun _ _ e => tails_symm e)
  rw [mask,same_panel (M := M) (f := f) agree gs as high.le] at kept
  rw [advance_iff tight high (cap.trans (L.cap.trans (Nat.sub_le _ _)))]
  refine ⟨?_,?_⟩
  · unfold foldStep
    rw [same_panel agree gs as high.le]
    exact kept
  · intro z mz
    obtain ⟨edge,nz⟩ := valid z mz
    refine ⟨edge,?_⟩
    rw [panel,panel] at nz
    split_ifs at nz
    · exact nz
    all_goals simp [UMP.Restore.minor] at nz

end UMP.Shell.Chain.Probe.Sweep
