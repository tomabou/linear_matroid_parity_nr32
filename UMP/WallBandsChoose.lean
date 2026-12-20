import UMP.WallBandsStep
import UMP.WallVisibleStarBase
import UMP.WallVisibleMiddle

/-! # Both directions of one band pass

Low grades use the actual helper star. Its zero transfer table need not
be scanned to start the middle, whose edges come from the paired ends.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
open Dictionary Config Cover Finset Augment Peel Reverse
open Face.Stair Face.Stair.Layout
set_option synthInstance.maxSize 4096

variable {n r N : ℕ} {F : Type} [Field F] [DecidableEq F]
    {s : Selection n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {b : Band n r N F}
    {old : Stage n r N F}

inductive ChoiceAt (prev : Cache n r N F) (b : Band n r N F) (old : Stage n r N F) where
  | low (reach : Visible.Routes prev b.positions)
  | central (ps : List (Frozen.Pivot (Node n r N)))
  | next (layout : LayoutAt prev b old)

def advance (s : Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F) (j : ℕ)
    (H : Wall n r N) : ChoiceAt prev b old → Stage n r N F
  | .low reach =>
      ⟨Visible.star s Z t j H prev b.positions reach,fun _ => ∅,0,0,0⟩
  | .central ps =>
      let rows := (b.positions.filter fun x => x.2).map Prod.fst
      ⟨Visible.middle s Z t j H ps rows,fun _ => ∅,0,0,0⟩
  | .next d => step s Z t j H d

theorem advance_bound (s : Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (c : ChoiceAt prev b old) :
    let u := advance s Z t j H c
    u.charge s Z t j H + u.credit ≤ old.credit +
      (71*b.positions.length + 170*b.entries.length + 116) := by
  cases c with
  | next d =>
    refine (step_bound s Z t j H d).trans ?_
    omega
  | central ps =>
    let u := advance s Z t j H (old := old) (b := b) (prev := prev) (.central ps)
    let rows := (b.positions.filter fun x => x.2).map Prod.fst
    obtain ⟨v,e,w⟩ := Visible.middle_size s Z t j H ps rows
    change u.packet.edges.length = rows.length at e
    change weight u.packet.col = u.packet.size at w
    change u.packet.size = 2*rows.length at v
    have small : rows.length ≤ b.positions.length := by
      rw [show rows = (b.positions.filter fun x => x.2).map Prod.fst from rfl,List.length_map]
      exact List.length_filter_le _ _
    have cost := Stage.planner_le s Z t j H u
    have free : weight u.full = 0 := by simp [weight,u,advance]
    have p : u.pops = 0 := rfl
    have a : u.candidates = 0 := rfl
    have m : u.traces = 0 := rfl
    change u.charge s Z t j H + u.credit ≤ _
    unfold Stage.charge Stage.graphSize Stage.credit
    omega
  | low reach =>
    let u := advance s Z t j H (old := old) (b := b) (prev := prev) (.low reach)
    obtain ⟨e,w,v⟩ := Visible.star_count s Z t j H prev b.positions reach
    change u.packet.edges.length ≤ u.packet.size at e
    change weight u.packet.col = 1 at w
    change u.packet.size ≤ b.positions.length+1 at v
    have cost := Stage.planner_le s Z t j H u
    have free : weight u.full = 0 := by simp [weight,u,advance]
    have p : u.pops = 0 := rfl
    have a : u.candidates = 0 := rfl
    have m : u.traces = 0 := rfl
    change u.charge s Z t j H + u.credit ≤ _
    unfold Stage.charge Stage.graphSize Stage.credit
    omega

variable {A : PairMatrix F r n} {ps : List (Frozen.Pivot (Node n r N))}
    {h : Completed A s Z}

theorem step_displays (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) {i l : ℕ} (hi : i < l)
    (d : LayoutAt prev ((prepare (frame s Z t j H prev) l).get i) old) :
    let g := (step s Z t j H d).packet
    Traversal.Displays g.live g.image := by
  exact Visible.packet_displays c cut valid hi _ _ _

end UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
