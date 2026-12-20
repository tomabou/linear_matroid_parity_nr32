import UMP.WallPruneCost
import UMP.WallTrimModel

/-! # From the actual scattered frame to one hit's packet bill -/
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


theorem trim_sparse :
    Stream.Prune.Sparse s Z t j ps (trim s Z t j ps) := by
  intro H _ prev _ i _ f b g
  have slack (z : ℕ) : z ≤ 5*z := by omega
  have eq : g = if beginAt s Z t j H + (i+1) ≤ t.tick H then
      Visible.star s Z t j H prev b.positions (routeAt s Z t j H ps prev i b.positions)
    else slim s Z t j H prev ps i b.entries := rfl
  by_cases low : beginAt s Z t j H + (i+1) ≤ t.tick H
  · rw [eq,ite_eq_left low]
    obtain ⟨m,q,v⟩ := Visible.star_count s Z t j H prev b.positions
      (routeAt s Z t j H ps prev i b.positions)
    exact ⟨v,m.trans (v.trans (slack _)),q.le.trans (Nat.succ_pos _ : 1 ≤ b.entries.length + 1)⟩
  · rw [eq,ite_eq_right low]
    obtain ⟨m,v,_⟩ := pruned_size s Z t j H prev ps i (uniqueRows s Z t j H prev ps i)
      (packedCols s Z t j H prev ps i b.entries)
    exact ⟨v,m.trans (v.trans (slack _)),
      (packed_weight s Z t j H prev ps i b.entries).trans (Nat.le_succ _)⟩

end UMP.HI.PhaseLink.Reduced.Static.Join

namespace UMP.HI.PhaseLink.Reduced.Static.Stream.Prune
open Dictionary Config Cover Finset Augment Peel Reverse Layers
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))}
variable {A : PairMatrix F r n} {x y : Node n r N}
    {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}


def volume (s : Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F) (j : ℕ)
    (z : Out n r N F × Archive n r N F) :=
  edges z.2 + vertices z.2 + keys z.2 + total (planner s Z t j) z.2 +
    Bands.scatterSize z.1 + Bands.identifiers s Z t j z.1

def survey (s : Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (mk : Packet.Make n r N F) : (WallOutput s Z t j × ℕ) × ℕ :=
  let z := inspect s Z t j mk
  ((fun H => z.1.cache H.val,z.1.slots),volume s Z t j z)

theorem survey_eq (mk : Packet.Make n r N F) :
    (survey s Z t j mk).1 = compactOutput s Z t j (invoke s Z t j (Packet.solver s Z t j mk)) := by
  simp only [survey,inspect,erase,compactOutput,← Stream.erase]

theorem trim_volume (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (lo : 2 ≤ j) (short : j < longLayer r) :
    (survey s Z t j (Join.trim s Z t j (ds.map Step2.pivot))).2 ≤ 450 * (n*r) :=
  (certified (Join.trim_models h good bound hit) Join.trim_sparse
    h good bound hit lo short).2.2

end UMP.HI.PhaseLink.Reduced.Static.Stream.Prune
