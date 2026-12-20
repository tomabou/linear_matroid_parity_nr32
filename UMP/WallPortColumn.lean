import UMP.WallPortUnique
import UMP.WallHighPacket
import UMP.WallTightStream

/-! # Every nonzero profile cell has an entry in its own band

Rows are reached physical positions. Columns use a representative of an
owner. The failed lookup uses the anchor, whose grade rules out every
nonzero entry. Hence the extra vertex incurs no hidden column of storage.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j i : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {H : Wall n r N} {prev : Cache n r N F}
    {x y : Node n r N} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))} {fuel : ℕ}
    {u u' : PointAt s Z t j H prev}
    {a a' : Visible.Vertex prev (highEnds s Z t j H prev i)}

theorem key_of_rep (ne : repPos s Z t j H prev i a ≠ Probe.anchor _) :
    Visible.ofPos (table s Z t j H prev) (repPos s Z t j H prev i a) =
    Visible.key prev (highEnds s Z t j H prev i) a := by
  let xs := table s Z t j H prev
  let target := Visible.key prev (highEnds s Z t j H prev i) a
  let p (x : Visible.Pos xs) := decide (Visible.ofPos xs x = target ∧
    recoveryGrade s Z t j H (i+1) xs x = beginAt s Z t j H + (i+1))
  change ((Probe.positions xs.length).find? p).getD (Probe.anchor _) ≠ Probe.anchor _ at ne
  change Visible.ofPos xs (((Probe.positions xs.length).find? p).getD (Probe.anchor _)) = target
  cases e : (Probe.positions xs.length).find? p with
  | none => rw [e] at ne; exact (ne rfl).elim
  | some z =>
    have found := List.find?_some e
    unfold p at found
    exact (of_decide_eq_true found).1

variable [DecidableEq F]
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (hi : i < limit s Z t j H)

include h good bound hit cut valid hi

theorem profile_bucket
    (mu : u ∈ frontRows s Z t j H prev (ds.map Step2.pivot) (i+1))
    (nz : profile s Z t j H prev (ds.map Step2.pivot) i u a ≠ 0) :
    let xs := table s Z t j H prev
    let f := Stream.frame s Z t j H prev
    let v := repPos s Z t j H prev i a
    v ≠ Probe.test _ ∧ v ≠ Probe.anchor _ ∧
    Visible.ofPos xs v = Visible.key prev (highEnds s Z t j H prev i) a ∧
    ∃ e ∈ ((prepare f (limit s Z t j H)).get i).entries,
      Stream.Bands.endpoints f e = (portAt s Z t j H xs (i+1) u,portAt s Z t j H xs (i+1) v) ∧
      arcValue (lookupTip s Z t j H) (Matrix.of (tightTable s Z t j (ds.map Step2.pivot))) f e =
        profile s Z t j H prev (ds.map Step2.pivot) i u a := by
  intro xs f v
  have sub : ∀ d ∈ xs, d ∈ table s Z t j H prev := fun _ m => m
  have L := recovery_layout h good bound hit cut valid sub (k := i+1) hi
  have cap := L.cap
  have pb : beginAt s Z t j H ≤ 2*t.tick H+1-(beginAt s Z t j H+(i+1)) := by omega
  have ru := (Probe.rows_iff pb).mp mu
  have gu : recoveryGrade s Z t j H (i+1) xs u =
      2*t.tick H+1-(beginAt s Z t j H+(i+1)) := ru.2.1
  have eq := expandedTest_complementary h good bound hit cut valid sub (i+1) 0 u v nz
  have gv : recoveryGrade s Z t j H (i+1) xs v = beginAt s Z t j H + (i+1) := by omega
  have no := graded_not_helper gv
  have nv : v ≠ Probe.test _ := fun e => no (e ▸ rfl)
  have ne : v ≠ Probe.anchor _ := fun e => no (e ▸ rfl)
  obtain ⟨e,_,mv,ev,localize⟩ := expandedTest_bucket h good bound hit cut valid sub
    ru.2.2 nv (k := i+1) (β := 0) nz (limit s Z t j H)
  exact ⟨nv,ne,key_of_rep ne,e,((localize i hi).1).mpr gv,mv,ev⟩


theorem profile_injective
    (mu : u ∈ frontRows s Z t j H prev (ds.map Step2.pivot) (i+1))
    (nz : profile s Z t j H prev (ds.map Step2.pivot) i u a ≠ 0)
    (mu' : u' ∈ frontRows s Z t j H prev (ds.map Step2.pivot) (i+1))
    (nz' : profile s Z t j H prev (ds.map Step2.pivot) i u' a' ≠ 0)
    (eq : portAt s Z t j H (table s Z t j H prev) (i+1) (repPos s Z t j H prev i a) =
      portAt s Z t j H (table s Z t j H prev) (i+1) (repPos s Z t j H prev i a')) :
    a = a' := by
  obtain ⟨nt,_,key,_⟩ := profile_bucket h good bound hit cut valid hi mu nz
  obtain ⟨nt',_,key',_⟩ := profile_bucket h good bound hit cut valid hi mu' nz'
  apply Visible.bucket_distinct (scheduleLog_contacts h good bound hit) cut valid hi
  rw [← key,← key']
  rcases pos_unique h good bound hit cut valid nt nt' eq with same|same
  · exact congrArg (Visible.ofPos _) same
  · exact same.1

end UMP.HI.PhaseLink.Reduced.Static.Join
