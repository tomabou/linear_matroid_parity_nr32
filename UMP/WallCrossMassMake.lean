import UMP.WallCrossMassShelf

/-! # One adaptive sweep for every exposed length of an actual wall -/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Shell.Chain.Probe Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {i k : ℕ}

section
variable (s Z t j ps)
abbrev Operators := ∀ H prev, WallStepper s Z t j H prev

variable (op : Operators s Z t j)

def adaptiveTrim : Packet.Make n r N F :=
  fun H prev f =>
    let routes := routeAt s Z t j H ps prev
    let idx := prepare f (limit s Z t j H)
    fun k =>
      let i := k - 1
      let b := idx.get i
      if beginAt s Z t j H + (i+1) ≤ t.tick H then
        Visible.star s Z t j H prev b.positions (routes i b.positions)
      else adaptiveSlim s Z t j H prev ps i (stepFor s Z t j H prev ps (op H prev)) b.entries


def adaptSweep : Packet.Make n r N F :=
  fun H prev f =>
    let ys := table s Z t j H prev
    let l := limit s Z t j H
    let M := memoTable s Z t j H ps ys
    let tapes := adaptTapes s Z t j H prev (op H prev) M
    let upper := readSweep s Z t j H prev M tapes
    let left := tapes.1 l
    let idx := prepare f l
    fun k =>
      let i := k-1
      let b := idx.get i
      if beginAt s Z t j H + (i+1) ≤ t.tick H then
        Visible.star s Z t j H prev b.positions
          (selectRoute prev ys (left.drop (l-(i+1))) b.positions)
      else upper i b.entries

theorem adaptSweep_eq : adaptSweep s Z t j ps op = adaptiveTrim s Z t j ps op := by
  funext H prev f k
  dsimp only [adaptSweep,adaptiveTrim]
  rw [memoTable_eq]
  split
  · rw [adapt_left,sweep_left s Z t j H prev ps 0]
    rfl
  · exact adapt_read s Z t j H prev ps (op H prev) (not_le.mp ‹_›) _

end

variable {A : PairMatrix F r n} {x y : Node n r N}
    {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)

include h good bound hit in
theorem adaptSweep_models (op : Operators s Z t j)
    (spec : ∀ H ∈ cuts s Z t j, ∀ prev, ChildrenOK s Z t j (ds.map Step2.pivot) H prev →
      ∀ k ≤ limit s Z t j H, t.tick H < beginAt s Z t j H + k →
        Sweep.ValidSteps
          (expandedTest s Z t j H (ds.map Step2.pivot) (table s Z t j H prev) k 0)
          (recoveryGrade s Z t j H k (table s Z t j H prev))
          (t.tick H) (beginAt s Z t j H) (beginAt s Z t j H + k)
          (stepFor s Z t j H prev (ds.map Step2.pivot) (op H prev))) :
    Packet.Models s Z t j (ds.map Step2.pivot) (adaptSweep s Z t j (ds.map Step2.pivot) op) := by
  rw [adaptSweep_eq]
  intro H mh prev ok k pos cap
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let es := ((prepare (Stream.frame s Z t j H prev) (limit s Z t j H)).get i).entries
  let log := ds.map Step2.pivot
  change (if beginAt s Z t j H + (i+1) ≤ t.tick H then
      lowPacket s Z t j H log prev i
    else adaptiveSlim s Z t j H prev log i (stepFor s Z t j H prev log (op H prev)) es).Represents _ _ _ _ _ _ _ _
  split
  · exact low_represents h good bound hit mh ok cap ‹_›
  · exact adaptive_represents h good bound hit mh ok cap (not_le.mp ‹_›)
      (spec H mh prev ok _ cap (not_le.mp ‹_›))
      (uniqueRows s Z t j H prev log i) (packedCols s Z t j H prev log i es)
      (unique_sub s Z t j H prev log i) (unique_covers h good bound hit mh ok)
      (packed_match h good bound hit mh ok cap)

theorem adaptSweep_sparse (op : Operators s Z t j) :
    Stream.Prune.Sparse s Z t j ps (adaptSweep s Z t j ps op) := by
  rw [adaptSweep_eq]
  intro H _ prev _ i _ f b g
  have slack (z : ℕ) : z ≤ 5*z := by omega
  have eq : g = if beginAt s Z t j H + (i+1) ≤ t.tick H then
      Visible.star s Z t j H prev b.positions (routeAt s Z t j H ps prev i b.positions)
    else adaptiveSlim s Z t j H prev ps i (stepFor s Z t j H prev ps (op H prev)) b.entries := rfl
  by_cases low : beginAt s Z t j H + (i+1) ≤ t.tick H
  · rw [ite_eq_left low] at eq
    rw [eq]
    obtain ⟨m,q,v⟩ := Visible.star_count s Z t j H prev b.positions
      (routeAt s Z t j H ps prev i b.positions)
    exact ⟨v,m.trans (v.trans (slack _)),q.le.trans (Nat.succ_pos _ : 1 ≤ b.entries.length + 1)⟩
  · rw [ite_eq_right low] at eq
    rw [eq]
    obtain ⟨m,v,_⟩ := adaptive_size s Z t j H prev ps i (stepFor s Z t j H prev ps (op H prev))
      (uniqueRows s Z t j H prev ps i)
      (packedCols s Z t j H prev ps i b.entries)
    exact ⟨v,m.trans (v.trans (slack _)),
      (packed_weight s Z t j H prev ps i b.entries).trans (Nat.le_succ _)⟩

end UMP.HI.PhaseLink.Reduced.Static.Join
