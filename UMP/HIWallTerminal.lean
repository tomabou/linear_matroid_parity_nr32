import UMP.HIWallHeight
import UMP.HIWallCounts
import UMP.HIWallMatch

/-! # Construct a paid terminal from an internal bud of a local cofactor -/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell.ChainWidth
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : ↥(maxima s Z t j)} {C K : Finset (Node n r N)}
    {q : Node n r N × Node n r N} {b : Bool}

variable [DecidableEq F] {k : ℕ} {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}

private theorem side_bound (P X : UMP.Selection n) (C : Finset (Node n r N)) :
    (P ∩ localSupport X C).card ≤ (localSupport P C).card := by
  rw [local_meet_side]
  exact card_le_card inter_subset_left

private theorem bitBound (u v : Bool) : (decide (u = v)).toNat ≤ 1 := by
  cases u <;> cases v <;> decide

/-- The same real support is used at both walls. The log determines both clocks;
the cofactor supplies a surviving eligible exit only for the child. At the parent
the deleted bud itself is the exit. No assumption on the rest of the menu. -/
noncomputable def bud_terminal_at (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (c : Contacts h t j ps) (e : BudEdge H q) {J : Finset (Node n r N)}
    (below : e.parent ⊆ J) (mq : q ∈ keptPairs s Z t j)
    (side : (setup s Z N).base q.2 = b)
    (nz : localColumn s Z t j ps J P (tagged s Z q.2) ≠ 0) :
    Terminal (localSupport (sideSet s b) e.child) (localSupport (sideSet s b) e.parent) := by
  classical
  let D := ((setup s Z N).frozen t j).positivePart
  let B := (setup s Z N).base
  let g := gate s Z t j (s ∆ P)
  let U := sideSet s b
  have sub := e.link.1.1.trans below
  have endK := e.common.2.2.1
  have nn : localColumn s Z t j ps J P ≠ 0 := fun eq => nz (congrFun eq _)
  have opposite : (setup s Z N).base q.1 ≠ b :=
    fun eq => c.src.aux_opposite mq (eq.trans side.symm)
  have child := c.src.below_count e.small sub mq e.tip e.out nn b
  simp only [decide_eq_false opposite,Bool.toNat_false,add_zero] at child
  have pass := c.src.below_pass e.large below endK nz
  have tip := c.src.dummy_labels.1 e.parent e.large
  let w := tip.choose
  have hw : w ∈ keptPairs s Z t j ∧ w.1 ∈ e.parent ∧ w.2 ∉ e.parent ∧ _ := tip.choose_spec
  have parent := c.src.below_count e.large below hw.1 hw.2.1 hw.2.2.1 nn b
  rw [pass.1,side,decide_eq_true rfl,Bool.toNat_true] at parent
  have atParent := c.eligible_level e.large hw.1 hw.2.1 hw.2.2.1 pass.2
  have eq := e.deadline c.src mq
  have gap := e.gap
  obtain ⟨nonneg,_,bottom,_⟩ :=
    local_height_range h good bound hit e.large hw.1 hw.2.1 hw.2.2.1 (e.link.1.1 e.tip)
  have roof : 0 < (localSupport P e.child).card ∧
      D.level q.1 + (localSupport P e.child).card + D.level q.1 ≤ D.nodeTime e.child := by
    obtain ⟨pos,z,mz,eligible⟩ := c.bud_pass_at J mq (sub e.tip) (below endK) nz e.small sub
      e.tip e.out
    have ceil := (local_height_range h good bound hit e.small mq e.tip e.out mz).2.2.2
    have he := c.eligible_level e.small mq e.tip e.out eligible
    dsimp only [D]
    exact ⟨pos,by omega⟩
  have cl := side_bound P U e.child
  have pl := side_bound P U e.parent
  let a := (decide ((g e.child).b = b)).toNat
  let d := (decide (B w.1 = b)).toNat
  have ba : a ≤ 1 := bitBound _ _
  have bd : d ≤ 1 := bitBound _ _
  refine {
    q := (D.level q.1).toNat
    p := (D.level w.1).toNat
    d := (D.nodeTime e.child).toNat
    D := (D.nodeTime e.parent).toNat
    chosen := P
    otherChild := (localSupport P e.child).card - (P ∩ localSupport U e.child).card
    otherParent := (localSupport P e.parent).card - (P ∩ localSupport U e.parent).card
    exits := a
    tip := d
    exits_bit := ba
    tip_bit := bd
    active := ?_
    child := ?_
    parent := ?_
    gate := ?_
    gap := ?_
    roof := ?_
    atBud := ?_ }
  all_goals
    dsimp only [a,d,B,D,g,U] at *
    omega

noncomputable def bud_terminal (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (c : Contacts h t j ps) (e : BudEdge H q) (mq : q ∈ keptPairs s Z t j)
    (side : (setup s Z N).base q.2 = b)
    (nz : localColumn s Z t j ps H.val P (tagged s Z q.2) ≠ 0) :
    Terminal (localSupport (sideSet s b) e.child) (localSupport (sideSet s b) e.parent) :=
  bud_terminal_at h good bound hit c e e.below mq side nz

end UMP.HI.PhaseLink.Reduced
