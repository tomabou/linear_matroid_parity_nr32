import UMP.HIShellSurfaceRun

/-! # The same chain, table and two-singleton test throughout a phase -/
namespace UMP.HI.Face.Stair
open Finset Dictionary Augment Layers
open scoped symmDiff
variable {n r a k : ℕ} {I E F : Type} [DecidableEq I] [Fintype I]
    [Field F] {A : PairMatrix F r n}
    {s t u : Selection n} {Z W Y : Finset (Fin r)} {b : Completed A s Z}
    {B : Table I E F r} {g : Fin n → I} {m : Menu I n} {x : I → Selection n → E}
    {w v : Tape I n}

/-- No original-matrix pivot test occurs among the constructors. -/
inductive History (B : Table I E F r) (g : Fin n → I) (m : Menu I n)
    (x : I → Selection n → E) (Z : Finset (Fin r)) (a : ℕ) (s : Selection n) :
    ℕ → Selection n → Finset (Fin r) → Tape I n → Prop
  | init : History B g m x Z a s 0 s Z (fun _ _ => ∅)
  | push {k : ℕ} {t u : Selection n} {W Y : Finset (Fin r)} {w v : Tape I n} :
      History B g m x Z a s k t W w →
      Trial B g m x w Z a s t W u Y v → History B g m x Z a s (k+1) u Y v

theorem History.sound (run : History B g m x Z a s k t W w)
    (rd : Ready A a s) (c : Contracts B g x b a) :
    Frozen b a (cells g) k t W ∧ Fits g m w (s ∆ t) := by
  induction run with
  | init =>
    refine ⟨.start,?_⟩
    rw [symmDiff_self]
    exact start _ _ _
  | push _ yes ih => exact advance B g m x _ rd ih.1 ih.2 c yes

theorem Trial.new_slots (yes : Trial B g m x w Z a s t W u Y v) :
    Fintype.card (Slots (gap (size g (s ∆ t)) (size g (s ∆ u)))) = 2*a+1 ∧
      Fintype.card (↥(W \ Y)) = 2 := by
  simp only [Slots,Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe]
  exact ⟨yes.2.2.2.2.2.1,yes.2.1⟩

variable [AddCommGroup E] [Module F E]

/-- Detect each genuine shortest gain after arbitrary previous replacements.
The representative may change. Even the heights of the prescribed gain
and the particular singleton mask obtained for it can be retained. -/
theorem History.detect (run : History B g m x Z a s k t W w)
    (rd : Ready A a s) (c : Contracts B g x b a) (law : Law B) (sp : Spans g m x F)
    (gain : Gain A t u) (d : distance t u = 2*a+1) :
    ∃ Y u' v, Change b a (cells g) t W u Y ∧ Trial B g m x w Z a s t W u' Y v ∧
      ∀ i, size g (s ∆ u') i = size g (s ∆ u) i := by
  obtain ⟨f,fit⟩ := run.sound rd c
  obtain ⟨num,len,p⟩ := published g rd f
  obtain ⟨Y,ch⟩ := Face.detect (blocks := cells g) rd ((f.run rd).1.endpoint rd).1 p gain d
  have tests : Probes g x b a t W := by
    intro D sub two
    rw [len,← Nat.succ_mul k]
    exact tests_of_surface x g _ law (c _ _ (sub.trans p.1) (more p.1 num sub two))
  obtain ⟨u',v,ok,heights⟩ := lift_change g m x w fit sp tests ch
  exact ⟨Y,u',v,ch,(trial_iff B g m x w rd f fit c).mpr ok,heights⟩

theorem History.close (run : History B g m x Z a s k t W w)
    (rd : Ready A a s) (c : Contracts B g x b a) (law : Law B) (sp : Spans g m x F)
    (fail : ¬∃ u Y v, Trial B g m x w Z a s t W u Y v) :
    PivotOK b t W ∧ (Z \ W).card = 2*k ∧ distance s t = k*(2*a+1) ∧ k*(2*a+1) ≤ r ∧
    ∃ l, l.length = k ∧ Segment A s (a+1) (l,t) ∧
      ∀ tail q, lengths s (l ++ tail) q =
        if tail.length < q ∧ q ≤ tail.length + k then 2*a+1 else lengths t tail q := by
  obtain ⟨f,fit⟩ := run.sound rd c
  exact finish B g m x w rd f fit c law sp fail

end UMP.HI.Face.Stair
