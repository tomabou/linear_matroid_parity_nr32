import UMP.WallFrontLevel
import UMP.WallVisibleStar
import UMP.WallVisibleCover
import UMP.WallJoinMatrix

/-! # Lower terminal packets of one physical table

Run the predecessor sweep once with no probe contacts. Its stored rows
give every positive lower length a fixed route per visible key. The
selected list is in descending grade order. Predecessors do not have
to be canonical choices at intermediate stages.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Sum
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N : ℕ} {s P : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H C : Wall n r N} {ps : List (Frozen.Pivot (Node n r N))} {prev : Cache n r N F}
    {xs : List (Records.Pair n r N F)} {d : Plan n r N}
open Shell.Chain Shell.Chain.Probe
variable [Field F] [DecidableEq F]
variable {i k l : ℕ}

section
variable (s Z t j H ps prev)

def layerTape :=
  let ys := table s Z t j H prev
  let a := recoveryGrade s Z t j H 0 ys
  let B := expandedTest s Z t j H ps ys 0 0
  forward B a (indexed a) (beginAt s Z t j H) (limit s Z t j H)

def selectRoute (prev : Cache n r N F) (ys : List (Records.Pair n r N F))
    (ls : List (Links (Fin ys.length))) (ends : List (Visible.End n r N F)) :
    Visible.Routes prev ends :=
  let positions := (ls.headD []).map Prod.fst
  fun v => (positions.find? fun u =>
    decide (Visible.key prev ends v = Visible.ofPos ys u)).map fun u =>
      (backtrack ls u).map ys.get

def routeAt : (i : ℕ) → (ends : List (Visible.End n r N F)) → Visible.Routes prev ends :=
  let ys := table s Z t j H prev
  let l := limit s Z t j H
  let rows := (layerTape s Z t j H ps prev).history
  fun i => selectRoute prev ys (rows.drop (l-(i+1)))

def lowPacket (i : ℕ) :=
  let ends := Visible.bucket s Z t j H prev (limit s Z t j H) i
  Visible.star s Z t j H prev ends (routeAt s Z t j H ps prev i ends)

end

theorem route_eq (hi : i < limit s Z t j H)
    (ends : List (Visible.End n r N F)) :
    routeAt s Z t j H ps prev i ends = selectRoute prev (table s Z t j H prev)
      (rowAt s Z t j H ps prev (i+1)).history ends := by
  unfold routeAt layerTape
  dsimp only
  rw [history_drop hi]
  rfl

omit [Field F] [DecidableEq F] in
theorem choose_route {ys : List (Records.Pair n r N F)} {ls : List (Links (Fin ys.length))}
    {ends : List (Visible.End n r N F)} {v : Visible.Vertex prev ends}
    (routed : selectRoute prev ys ls ends v = some xs) :
    ∃ u ∈ (ls.headD []).map Prod.fst,
      Visible.key prev ends v = Visible.ofPos ys u ∧
      (backtrack ls u).map ys.get = xs := by
  obtain ⟨u,found,eq⟩ := Option.map_eq_some_iff.mp routed
  have ok := List.find?_some found
  exact ⟨u,List.mem_of_find?_eq_some found,of_decide_eq_true ok,eq⟩

omit [Field F] [DecidableEq F] in
theorem route_some {ys : List (Records.Pair n r N F)} {ls : List (Links (Fin ys.length))}
    {ends : List (Visible.End n r N F)} {v : Visible.Vertex prev ends}
    {u : Probe.Position ys.length}
    (m : u ∈ (ls.headD []).map Prod.fst)
    (key : Visible.key prev ends v = Visible.ofPos ys u) :
    ∃ zs, selectRoute prev ys ls ends v = some zs := by
  unfold selectRoute
  cases e : ((ls.headD []).map Prod.fst).find?
      (fun w => decide (Visible.key prev ends v = Visible.ofPos ys w)) with
  | none => exact ((List.find?_eq_none.mp e u m) (by simp [key])).elim
  | some w => exact ⟨_,rfl⟩

end UMP.HI.PhaseLink.Reduced.Static.Join
