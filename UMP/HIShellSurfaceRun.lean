import UMP.HIShellSurfaceStep

/-! # From tests of new positions alone to the frozen phase contract -/
namespace UMP.HI.Face.Stair
open Finset Dictionary Augment Layers
open scoped symmDiff
variable {n r a k : ℕ} {I E F : Type} [DecidableEq I] [Fintype I]
    [Field F] {A : PairMatrix F r n}
    {s t u : Selection n} {Z W Y : Finset (Fin r)} {b : Completed A s Z}
    (B : Table I E F r) (g : Fin n → I) (m : Menu I n) (x : I → Selection n → E)
    (w : Tape I n)

open Matrix Shell.Chain

/-- The static root identity still to prove from the positive cuts. -/
def Contracts (b : Completed A s Z) (a : ℕ) : Prop :=
  ∀ (j : ℕ) (D : Finset (Fin r)), D ⊆ Z → (Z \ D).card = 2*j →
    Reads x g (Z \ D) B (j*(2*a+1)) (fun Q => PivotOK b (s ∆ Q) D)

def accepts (s t u : Selection n) (Z W Y : Finset (Fin r)) (v : Tape I n) : Prop :=
  let j := extra x (size g (s ∆ t)) (size g (s ∆ u)) (W \ Y) v
  ((current x B (size g (s ∆ t)) (Z \ W) w).submatrix j j).det ≠ 0

def Trial (Z : Finset (Fin r)) (a : ℕ) (s t : Selection n) (W : Finset (Fin r))
    (u : Selection n) (Y : Finset (Fin r)) (v : Tape I n) : Prop :=
  Y ⊆ W ∧ (W \ Y).card = 2 ∧ Fits g m v (s ∆ u) ∧ Keeps g w v (s ∆ t) ∧
  (∀ i, size g (s ∆ t) i ≤ size g (s ∆ u) i) ∧
  added g (s ∆ t) (s ∆ u) = 2*a+1 ∧ accepts B g x w s t u Z W Y v

theorem published (rd : Ready A a s) (f : Frozen b a (cells g) k t W) :
    (Z \ W).card = 2*k ∧ distance s t = k*(2*a+1) ∧ PivotOK b t W := by
  obtain ⟨walk,p⟩ := f.run rd
  refine ⟨?_,(walk.volume rd).1,p⟩
  rw [card_sdiff_of_subset p.1]
  have := b.2
  have := ((pivot_iff b).mp p).2.2
  have := (walk.endpoint rd).2
  omega

theorem more {j : ℕ} (old : W ⊆ Z) (num : (Z \ W).card = 2*j) (sub : Y ⊆ W)
    (two : (W \ Y).card = 2) : (Z \ Y).card = 2*(j+1) := by
  rw [card_sdiff_of_subset (sub.trans old)]
  rw [card_sdiff_of_subset old] at num
  rw [card_sdiff_of_subset sub] at two
  have := card_le_card old
  have := card_le_card sub
  omega

theorem agree (rd : Ready A a s) (f : Frozen b a (cells g) k t W)
    (fit : Fits g m w (s ∆ t)) (c : Contracts B g x b a) {v : Tape I n}
    (sub : Y ⊆ W) (two : (W \ Y).card = 2) (fv : Fits g m v (s ∆ u))
    (keep : Keeps g w v (s ∆ t)) (inc : ∀ i, size g (s ∆ t) i ≤ size g (s ∆ u) i)
    (cost : added g (s ∆ t) (s ∆ u) = 2*a+1) :
    (accepts B g x w s t u Z W Y v ↔ PivotOK b u Y) ∧
    (accepts B g x w s t u Z W Y v →
      residual (current x B (size g (s ∆ t)) (Z \ W) w)
        (extra x (size g (s ∆ t)) (size g (s ∆ u)) (W \ Y) v) =
      current x B (size g (s ∆ u)) (Z \ Y) v) := by
  obtain ⟨num,d,p⟩ := published g rd f
  have before : (s ∆ t).card = k*(2*a+1) := by rw [← volume g,volume_delta,d]
  have after : (s ∆ u).card = (k+1)*(2*a+1) := by
    rw [← volume g,volume_delta,added_delta g (readback g m w v fit fv keep inc),cost,d,
      Nat.succ_mul k]
  have early := c k W p.1 num _ before _ rfl
  have late := c (k+1) Y (sub.trans p.1) (more p.1 num sub two) _ after _ rfl
  simp only [symmDiff_symmDiff_cancel_left] at early late
  have nz : ((full B).submatrix (points x (size g (s ∆ t)) (Z \ W) w)
      (points x (size g (s ∆ t)) (Z \ W) w)).det ≠ 0 := by
    rw [unpack B x g _ _ fit rfl]
    exact early.mp p
  obtain ⟨eq,update⟩ := test_extra x B inc p.1 sub keep nz
  refine ⟨eq.trans ?_,update⟩
  rw [unpack B x g _ _ fv rfl]
  exact late.symm

theorem trial_iff (rd : Ready A a s) (f : Frozen b a (cells g) k t W)
    (fit : Fits g m w (s ∆ t)) (c : Contracts B g x b a) {v : Tape I n} :
    Trial B g m x w Z a s t W u Y v ↔ Push g m w b a t W u Y v := by
  unfold Trial Push
  apply and_congr_right; intro sub
  apply and_congr_right; intro two
  apply and_congr_right; intro fv
  apply and_congr_right; intro keep
  apply and_congr_right; intro inc
  apply and_congr_right; intro cost
  exact (agree B g m x w rd f fit c sub two fv keep inc cost).1

theorem advance (rd : Ready A a s) (f : Frozen b a (cells g) k t W)
    (fit : Fits g m w (s ∆ t)) (c : Contracts B g x b a) {v : Tape I n}
    (yes : Trial B g m x w Z a s t W u Y v) :
    Frozen b a (cells g) (k+1) u Y ∧ Fits g m v (s ∆ u) := by
  have push := (trial_iff B g m x w rd f fit c).mp yes
  exact ⟨f.step ((push_iff g m w fit).mp ⟨v,push⟩).1,push.2.2.1⟩

variable [AddCommGroup E] [Module F E]

theorem finish (rd : Ready A a s) (f : Frozen b a (cells g) k t W)
    (fit : Fits g m w (s ∆ t)) (c : Contracts B g x b a) (law : Law B)
    (sp : Spans g m x F)
    (fail : ¬∃ u Y v, Trial B g m x w Z a s t W u Y v) :
    PivotOK b t W ∧ (Z \ W).card = 2*k ∧ distance s t = k*(2*a+1) ∧ k*(2*a+1) ≤ r ∧
    ∃ l, l.length = k ∧ Segment A s (a+1) (l,t) ∧
      ∀ tail q, lengths s (l ++ tail) q =
        if tail.length < q ∧ q ≤ tail.length + k then 2*a+1 else lengths t tail q := by
  apply close g m x w rd f fit sp
  · intro Y sub two
    obtain ⟨num,d,p⟩ := published g rd f
    rw [d,← Nat.succ_mul k]
    exact tests_of_surface x g _ law (c _ _ (sub.trans p.1) (more p.1 num sub two))
  · rintro ⟨u,Y,v,push⟩
    exact fail ⟨u,Y,v,(trial_iff B g m x w rd f fit c).mpr push⟩

end UMP.HI.Face.Stair
