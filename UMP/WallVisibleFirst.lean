import UMP.WallVisibleBand
import UMP.WallJoinMatrix
import UMP.WallRecoverPhysical

namespace UMP.HI.PhaseLink.Reduced.Static.Visible
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Face.Stair Face.Stair.Layout Shell.HubCut Shell.TreeBasis
open Records
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {j : ℕ} {H C : Wall n r N} {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {prev : Cache n r N F} {k : ℕ}

/-!
Initial numerical transition. A child entrance can never occur at
the first grade above the parent tip. To enter a child in one step,
only its first bud or the private link from the inherited anchor can
be read. Every transition reduces to a scalar matrix entry or a unit.
-/
open Records.Plan Shell.Chain Matrix

variable {x : End n r N F} {p : Records.Pair n r N F}

def point (x : End n r N F) : Probe.Position [x.1].length :=
  if x.2 then .inr (.inl ⟨0,by simp⟩) else .inl ⟨0,by simp⟩

omit [Field F] in
theorem point_grade (x : End n r N F) :
    recoveryGrade s Z t j H k [x.1] (point x) = (side x).grade := by
  rcases x with ⟨_,(_|_)⟩ <;> rfl

theorem point_value (x : End n r N F) :
    recoveryVector s Z t j H k [x.1] (point x) =
      Named.maskedVector (stageMask s Z t j H k) (side x).value := by
  rcases x with ⟨_,(_|_)⟩ <;> rfl

variable (s Z t j H ps) in
def contactAt (z : Node n r N) : F :=
  Shell.Border.Cuts.alt (Matrix.of (tightTable s Z t j ps))
    (tagged s Z (lookupTip s Z t j H)) (tagged s Z z)

variable (s Z t j H ps) in
def launch : PortID n r N → F
  | .atom i b => contactAt s Z t j H ps (.inl (i,!b))
  | .exit K 1 _ => if lookupTip s Z t j H ∈ K then -1
      else contactAt s Z t j H ps (wallBud s Z t j K)
  | _ => 0

abbrev singleProbe (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (ps : List (Frozen.Pivot (Node n r N)))
    (p : Records.Pair n r N F) := Join.expandedTest s Z t j H ps [p] 1 0

theorem enter_contact (start : p.index = 1) :
    singleProbe s Z t j H ps p (Probe.anchor _) (.inl ⟨0,by simp⟩) =
      match p.owner with
      | .inl e => contactAt s Z t j H ps (.inl (e,false))
      | .inr K => if lookupTip s Z t j H ∈ K then -1
          else contactAt s Z t j H ps (wallBud s Z t j K) := by
  have e : singleProbe s Z t j H ps p (Probe.anchor _) (.inl ⟨0,by simp⟩) =
      installPin s Z t j H [p] (Join.numeric s Z t j H ps [p] 1 0)
        (.inr (.inr false)) (.inl p.owner) := by
    simp [singleProbe,Join.expandedTest,physical,expanded,later,Records.Plan.step,start,Probe.anchor,
      Shell.Chain.project,Records.Plan.owner]
  rw [e,installPin,of_apply,Join.numeric_contact _ _ _ _ _ _ _ _ _ _ _
    (by simp [Join.probe]) (by simp [Join.probe])]
  cases p.owner with
  | inl i =>
    simp [pin,Join.clash,collapseKey,Join.rawValue,Join.first,Records.anchor,atom,
      Records.axis,single_dotProduct,contactAt]
  | inr K =>
    by_cases here : lookupTip s Z t j H ∈ K <;>
      simp [pin,Join.clash,collapseKey,Join.rawValue,Join.first,Records.anchor,entrance,
        here,Records.axis,single_dotProduct,contactAt]

theorem atom_contact (e : Fin n) :
    singleProbe s Z t j H ps (direct s Z t j e) (Probe.anchor _)
      (.inr (.inl ⟨0,by simp⟩)) = contactAt s Z t j H ps (.inl (e,true)) := by
  let p := direct s Z t j e
  have a : singleProbe s Z t j H ps p (Probe.anchor _) (.inr (.inl ⟨0,by simp⟩)) =
      Join.numeric s Z t j H ps [p] 1 0 (.inr (.inr false)) (.inr (.inl ⟨0,by simp⟩)) := rfl
  rw [a,Join.numeric_contact _ _ _ _ _ _ _ _ _ _ _
    (by simp [Join.probe]) (by simp [Join.probe])]
  simp [p,Join.clash,collapseKey,Records.Plan.owner,Join.rawValue,direct,Records.anchor,atom,
    Records.axis,single_dotProduct,contactAt]

variable [DecidableEq F] {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {v₁ v₂ : Node n r N}

theorem enter_later (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j v₁ v₂)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (ch : Child ((setup s Z N).frozen t j).positivePart H C)
    {a : Option (UMP.Selection n)} (mem : (k,a) ∈ ladder C (prev C)) :
    beginAt s Z t j H + 2 < (entrance s Z t j H C k).grade ∧
    beginAt s Z t j H + k ≤ beginAt s Z t j C + k := by
  have c := scheduleLog_contacts h good bound hit
  obtain ⟨lo,hi,_⟩ := mem_ladder.mp mem
  have room := (last_room h good bound hit ch (valid C ch) (lo.trans_le hi)).2
  obtain ⟨mq,l,u⟩ := split_read c cut
  have lower := (local_height_range h good bound hit cut mq l u
    (ch.2.1.1 (split_read c ch.1).2.1)).2.2.1
  have low : beginAt s Z t j H ≤ beginAt s Z t j C := Int.toNat_le_toNat lower
  rw [logged_nodeTime h good bound hit cut] at room
  rw [entrance_grade]
  omega

theorem first_spec (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j v₁ v₂)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (m : x.1 ∈ table s Z t j H prev) (gr : (side x).grade = beginAt s Z t j H + 1) :
    leading prev x = true ∧ x.1.index = 1 ∧
    singleProbe s Z t j H (ds.map Step2.pivot) x.1 (Probe.anchor _) (Probe.swap (point x)) =
      launch s Z t j H (ds.map Step2.pivot) (label x) := by
  have c := scheduleLog_contacts h good bound hit
  obtain ⟨p,b⟩ := x
  change p ∈ table s Z t j H prev at m
  rcases (mem_table c cut).mp m with ⟨e,_,rfl⟩|⟨K,ch,l,a,mem,rfl⟩
  · cases b
    · exact ⟨rfl,rfl,atom_contact e⟩
    · exact ⟨rfl,rfl,enter_contact (p := direct s Z t j e) rfl⟩
  obtain ⟨late,le⟩ := enter_later h good bound hit cut valid ch mem
  have pos := (mem_ladder.mp mem).1
  cases b
  · change (entrance s Z t j H K l).grade = _ at gr
    omega
  · change beginAt s Z t j K + l = _ at gr
    have one : l = 1 := by omega
    subst l
    exact ⟨rfl,rfl,enter_contact (p := Records.materialize s Z t j H K (prev K) (1,a)) rfl⟩

end UMP.HI.PhaseLink.Reduced.Static.Visible
