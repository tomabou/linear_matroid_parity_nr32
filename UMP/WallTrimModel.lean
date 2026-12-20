import UMP.WallTrim
import UMP.WallPortColumn

/-! # Nonzero packet entries come from the scattered stream

On the concrete frame, every nonzero coefficient has a descriptor in
its own band. The actual packet uses no dense column initializer.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Sum
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N : ℕ} {s P : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H C : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {xs : List (Records.Pair n r N F)} {d : Plan n r N}
open Shell.Chain Shell.Chain.Probe
variable [Field F] [DecidableEq F]
variable {i k l : ℕ}
open Stream.Bands

variable {A : PairMatrix F r n} {x y : Node n r N}
    {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)

include h good bound hit cut valid in
theorem packed_match (hi : i < limit s Z t j H) :
    let f := Stream.frame s Z t j H prev
    let b := (prepare f (limit s Z t j H)).get i
    let log := ds.map Step2.pivot
    let rows := uniqueRows s Z t j H prev log i
    ∀ a (m : ℕ), ((packedCols s Z t j H prev log i b.entries a)[m]?).getD (0 : F) =
      ((Visible.highCol prev (highEnds s Z t j H prev i) rows
        (profile s Z t j H prev log i) a)[m]?).getD 0 := by
  intro f b log rows a m
  let key := addressAt s Z t j H prev i
  let pos := repPos s Z t j H prev i
  let col := profile s Z t j H prev log i
  have mem (u : Fin rows.length) : rows.get u ∈ frontRows s Z t j H prev log (i+1) :=
    unique_sub s Z t j H prev log i _ (rows.get_mem u)
  have inj := row_injective s Z t j H prev log i
  have uniq (u : Fin rows.length) (v w : Visible.Vertex prev (highEnds s Z t j H prev i))
      (mv : col (rows.get u) v ≠ 0) (mw : col (rows.get u) w ≠ 0)
      (e : key (pos v) = key (pos w)) : v = w :=
    profile_injective h good bound hit cut valid hi (mem u) mv (mem u) mw e
  have full (u : Fin rows.length) (v : Visible.Vertex prev (highEnds s Z t j H prev i))
      (mv : col (rows.get u) v ≠ 0) :
      ∃ e ∈ b.entries, Stream.Bands.endpoints f e = (key (rows.get u),key (pos v)) := by
    obtain ⟨_,_,_,e,me,eq,_⟩ := profile_bucket h good bound hit cut valid hi (mem u) mv
    exact ⟨e,me,eq⟩
  let _ : DecidableEq (Records.Port n r N F) := portEq
  refine (scatter_read (key ∘ rows.get) (key ∘ pos) (col ∘ rows.get)
    (Stream.Bands.endpoints f) b.entries inj uniq full a m).trans ?_
  let es := highEnds s Z t j H prev i
  let owner := projectPos s Z t j H prev i
  let path := selectedPath s Z t j H prev log (i+1)
  split
  · next h => exact (Visible.high_coeff s Z t j H prev es rows [] owner col path a ⟨m,h⟩).symm
  · next h => exact (Visible.high_zero s Z t j H prev es rows [] owner col path a m h).symm

include h good bound hit in
theorem trim_models :
    Packet.Models s Z t j (ds.map Step2.pivot) (trim s Z t j (ds.map Step2.pivot)) := by
  intro H mh prev ok k pos cap
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let es := ((prepare (Stream.frame s Z t j H prev) (limit s Z t j H)).get i).entries
  let log := ds.map Step2.pivot
  change (if beginAt s Z t j H + (i+1) ≤ t.tick H then
      lowPacket s Z t j H log prev i
    else slim s Z t j H prev log i es).Represents _ _ _ _ _ _ _ _
  split
  · exact low_represents h good bound hit mh ok cap ‹_›
  · exact pruned_represents h good bound hit mh ok cap (not_le.mp ‹_›)
      (uniqueRows s Z t j H prev log i) (packedCols s Z t j H prev log i es)
      (unique_sub s Z t j H prev log i) (unique_covers h good bound hit mh ok)
      (packed_match h good bound hit mh ok cap)

end UMP.HI.PhaseLink.Reduced.Static.Join

namespace UMP.HI.Face.Stair.Logged.Compact
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ}

theorem trimGraph_models (A : PairMatrix F r n) : ModelsAtHits A (trimGraph F n r) := by
  intro s Z T a t ds x y lo hi h good rd hit
  exact Static.Join.trim_models h good (Nat.le_add_right (2*n) r) hit

theorem trimGraph_required (A : PairMatrix F r n) :
    Required A (install (trimGraph F n r)) := ModelsAtHits.required (trimGraph_models A)

theorem trimGraph_onWalls (A : PairMatrix F r n) :
    OnWalls A (guard (install (trimGraph F n r))) := Required.onWalls (trimGraph_required A)

end UMP.HI.Face.Stair.Logged.Compact
