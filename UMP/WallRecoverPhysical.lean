import UMP.WallRecoverNames
import UMP.WallRecoverRay
import UMP.WallRecoverScan
import UMP.WallProbeSideEntries
import UMP.WallRecordStages

/-! # Recovery uses the actual physical names and levels of the wall -/

namespace UMP.HI.PhaseLink.Reduced.Static.Records.Plan

open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Shell.Chain
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {prev : Cache n r N F} {xs : List (Pair n r N F)}

private theorem masked_axis {v : Node n r N ⊕ Node n r N → F} (mask : Node n r N → Bool)
    (a : Band.Axis v) : Band.Axis (Named.maskedVector mask v) := by
  obtain ⟨i,h⟩ := a
  refine ⟨i,fun z m => h z ?_⟩
  exact fun zero => m (by simp [Named.maskedVector,zero])

theorem recovery_two (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (i : Probe.Position xs.length) :
    Band.Two (recoveryVector s Z t j H k xs i) := by
  have raw : Band.Two (recoveryColumn s Z t j H xs i) := by
    rcases i with i|i|(_|_)
    · exact (table_sparse c mh valid (onTable _ (xs.get_mem i))).1.two
    · exact (table_sparse c mh valid (onTable _ (xs.get_mem i))).2
    · exact (axis_narrow s Z (F := F) (lookupTip s Z t j H)).two
    · exact ⟨.inl (lookupTip s Z t j H),.inl (lookupTip s Z t j H),fun _ nz => (nz rfl).elim⟩
  obtain ⟨a,b,w⟩ := raw
  exact ⟨a,b,fun z m => w z (fun zero => m (by simp [recoveryVector,Named.maskedVector,zero]))⟩

variable [DecidableEq F] {x y : Node n r N} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))} {fuel : ℕ}

theorem recovery_layout (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (cap : k ≤ limit s Z t j H) :
    Probe.Layout (recoveryGrade s Z t j H k xs) Probe.swap (Probe.anchor _) (Probe.test _)
      (t.tick H) (beginAt s Z t j H) (beginAt s Z t j H+k) := by
  have c := scheduleLog_contacts h good bound hit
  obtain ⟨mq,l,o⟩ := split_read c mh
  obtain ⟨nn,lo,_⟩ := local_height_range h good bound hit mh mq l o l
  have time := logged_nodeTime h good bound hit mh
  have paid := (le_min_iff.mp (le_min_iff.mp cap).2).1
  have len (i : Fin xs.length) := (table_bounded h good bound hit mh valid
    (onTable _ (xs.get_mem i))).2.2.2.2
  dsimp only [beginAt] at *
  refine ⟨by omega,by omega,rfl,rfl,by simp [Probe.anchor,Probe.test],?_,?_⟩
  · rintro (i|i|b) <;> rfl
  · rintro (i|i|(_|_)) a b
    · exact ⟨by simp [Probe.swap],(Nat.add_comm _ _).trans (len i)⟩
    · exact ⟨by simp [Probe.swap],len i⟩
    · exact (a rfl).elim
    · exact (b rfl).elim

/-- At a high terminal grade, a wide child exit forces one of the other
physical positions to be the private, invisible entrance at the reflected
index. This uses the actual child clock, even for gaps before the exit. -/
theorem recovery_private (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (pre : Prefixes xs)
    (high : t.tick H < beginAt s Z t j H + k) {u : Probe.Position xs.length}
    (gu : recoveryGrade s Z t j H k xs u = beginAt s Z t j H + k)
    (wide : ¬Band.Axis (recoveryVector s Z t j H k xs u)) :
    ∃ w, w ≠ u ∧ recoveryGrade s Z t j H k xs w = beginAt s Z t j H + k ∧
      recoveryVector s Z t j H k xs w = 0 := by
  have c := scheduleLog_contacts h good bound hit
  have raw : ¬Band.Axis (recoveryColumn s Z t j H xs u) := fun a => wide (masked_axis _ a)
  rcases u with i|i|(_|_)
  · exact (raw (table_sparse c mh valid (onTable _ (xs.get_mem i))).1).elim
  · change ¬Band.Axis (xs.get i).exit.value at raw
    change (xs.get i).exit.grade = _ at gu
    rcases (mem_table c mh).mp (onTable _ (xs.get_mem i)) with ⟨_,_,eq⟩|⟨C,ch,m,a,mem,eq⟩
    · rw [← eq] at raw
      exact (raw (axis_narrow _ _ _)).elim
    obtain ⟨lo,hi,_⟩ := mem_ladder.mp mem
    have room := (last_room h good bound hit ch (valid C ch) (lo.trans_le hi)).2
    rw [logged_nodeTime h good bound hit mh] at room
    rw [← eq] at gu
    change beginAt s Z t j C + m = _ at gu
    let d := 2*t.tick H+1-(beginAt s Z t j H+k)-beginAt s Z t j C
    have dlo : 2 ≤ d := by dsimp only [d]; omega
    have dhi : d ≤ m-1 := by dsimp only [d]; omega
    have mi : step xs i = m-1 := by rw [step,← eq]; rfl
    have oi : owner xs i = .inr C := by rw [owner,← eq]; rfl
    have earlier : ∃ q, owner xs q = .inr C ∧ step xs q = d := by
      rcases dhi.eq_or_lt with e|lt
      · exact ⟨i,oi,mi.trans e.symm⟩
      obtain ⟨q,oq,sq⟩ := Shell.Chain.Prefix.earlier (owner xs) (step xs) pre i d (lt.trans_eq mi.symm)
      exact ⟨q,oq.trans oi,sq⟩
    obtain ⟨q,oq,sq⟩ := earlier
    rw [owner] at oq
    rw [step] at sq
    rcases (mem_table c mh).mp (onTable _ (xs.get_mem q)) with ⟨_,_,dq⟩|⟨D,_,b,l,_,de⟩
    · exact nomatch (congrArg Pair.owner dq).trans oq
    have e : D = C := Sum.inr.inj ((congrArg Pair.owner de).trans oq)
    subst D
    rw [← de] at sq
    change b - 1 = d at sq
    have ne : b ≠ 1 := by omega
    refine ⟨.inl q,by simp,?_,?_⟩
    · rw [recoveryGrade,← de]
      change (entrance s Z t j H C b).grade = _
      rw [entrance_grade]
      dsimp only [d] at *
      omega
    · funext z
      rw [recoveryVector,recoveryColumn,← de]
      simp [materialize,entrance,ne,Named.maskedVector]
  · exact (raw (axis_narrow _ _ _)).elim
  · exact (raw ⟨.inl (lookupTip s Z t j H),fun z nz => (nz rfl).elim⟩).elim

end UMP.HI.PhaseLink.Reduced.Static.Records.Plan
