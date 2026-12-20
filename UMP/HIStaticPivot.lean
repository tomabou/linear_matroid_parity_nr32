import UMP.HIStaticShell
import UMP.DictionaryRun

/-! # Refresh using a single frozen fundamental matrix -/

namespace UMP.HI.Face
open Finset Layers Dictionary Augment
open scoped symmDiff
variable {F : Type} [Field F] {r n a k : ℕ} {s t u : Selection n}
    {A : PairMatrix F r n} {blocks : List (Selection n)}
    {Z W Y : Finset (Fin r)} {b : Completed A s Z}

def Change (b : Completed A s Z) (a : ℕ) (blocks : List (Selection n))
    (t : Selection n) (W : Finset (Fin r)) (u : Selection n) (Y : Finset (Fin r)) : Prop :=
  Y ⊆ W ∧ (W \ Y).card = 2 ∧ refresh blocks (s ∆ t) (s ∆ u) = true ∧
  distance s u = distance s t + (2*a+1) ∧ PivotOK b u Y

/-- A real shortest gain is detected even with the current singleton mask. -/
theorem detect (rd : Ready A a s) (h : Tight A a s t) (p : PivotOK b t W)
    (g : Gain A t u) (d : distance t u = 2*a+1) :
    ∃ Y, Change b a blocks t W u Y := by
  have m : Move A a blocks s t u := move_of_gain rd h g d
  obtain ⟨sub,bw⟩ := (pivot_iff b).mp p
  obtain ⟨Y,y,bY,num⟩ := shortest_completed bw (t := u) ⟨g,fun v gv => d.le.trans ((h.ready rd).2 v gv)⟩
  refine ⟨Y,y,num,m.2.2,?_,(pivot_iff b).mpr ⟨y.trans sub,bY⟩⟩
  obtain ⟨j,c⟩ := Nat.exists_eq_add_of_le h.card
  have cu : u.card = s.card + (j+1) := by rw [g.2,c,Nat.add_assoc]
  rw [(weight_iff c).mp h.2,(weight_iff cu).mp m.1.2,Nat.succ_mul j]

theorem Change.move (c : Change b a blocks t W u Y)
    (h : Tight A a s t) (p : PivotOK b t W) : Move A a blocks s t u := by
  obtain ⟨sub,num,f,d,ok⟩ := c
  have step : Step ((pivot_iff b).mp p).2 u Y :=
    ⟨(pivot_iff _).mpr ⟨sub,((pivot_iff b).mp ok).2⟩,num⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h.card
  have cu : u.card = s.card + (j+1) := by rw [step.gain.2,hj,Nat.add_assoc]
  refine ⟨⟨step.gain.1,(weight_iff cu).mpr ?_⟩,step.gain.2,f⟩
  rw [d,(weight_iff hj).mp h.2,Nat.succ_mul j]

inductive Frozen (b : Completed A s Z) (a : ℕ) (blocks : List (Selection n)) :
    ℕ → Selection n → Finset (Fin r) → Prop
  | start : Frozen b a blocks 0 s Z
  | step {k : ℕ} {t u : Selection n} {W Y : Finset (Fin r)} :
      Frozen b a blocks k t W → Change b a blocks t W u Y → Frozen b a blocks (k+1) u Y

theorem Frozen.run (f : Frozen b a blocks k t W) (rd : Ready A a s) :
    Walk A a blocks s k t ∧ PivotOK b t W := by
  induction f with
  | start => exact ⟨.start,(pivot_iff b).mpr ⟨Subset.rfl,b⟩⟩
  | step _ m ih =>
    exact ⟨.step ih.1 (m.move (ih.1.endpoint rd).1 ih.2),m.2.2.2.2⟩

/-- The negative query here is only about the initial minor and the two
additional singleton deletions. The witness for lengths may differ from
the successive selections stored in the search. -/
theorem Frozen.close (f : Frozen b a blocks k t W) (rd : Ready A a s)
    (fail : ¬∃ u Y, Change b a blocks t W u Y) :
    PivotOK b t W ∧ (Z \ W).card = 2*k ∧ distance s t = k*(2*a+1) ∧ k*(2*a+1) ≤ r ∧
    ∃ l, l.length = k ∧ Segment A s (a+1) (l,t) ∧
      ∀ tail q, lengths s (l ++ tail) q =
        if tail.length < q ∧ q ≤ tail.length + k then 2*a+1 else lengths t tail q := by
  obtain ⟨w,p⟩ := f.run rd
  obtain ⟨h,c⟩ := w.endpoint rd
  obtain ⟨d,bd⟩ := w.volume rd
  have endrd : Ready A (a+1) t := by
    apply Bulk.advance_ready (h.ready rd)
    rintro ⟨v,g,eq⟩
    exact fail ⟨v,detect rd h p g eq⟩
  obtain ⟨l,e,ch⟩ := (tight_iff_chain rd).mp ⟨h,c⟩
  refine ⟨p,?_,d,bd,l,e,⟨endrd,ch.segment.count,ch.segment.join⟩,?_⟩
  · have := ((pivot_iff b).mp p).2.2
    have := b.2
    rw [card_sdiff_of_subset p.1]
    omega
  · intro tail q
    rw [indexed ch,e]

end UMP.HI.Face
