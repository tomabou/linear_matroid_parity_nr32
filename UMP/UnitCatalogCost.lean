import UMP.UnitUndoRun
import UMP.UnitSlotCatalog

/-!
# Charging the complete wall directory

The width term per page includes copying and initializing all directories,
examining all possible block names, reversing the diary and traversing
both radix outputs. The per-name term includes the parent scans, the
distribution into the child and maximal lists, and writing the information
record. The incidence term includes endpoint tests, two side counts,
computing the length and the direct-pair test (at most one full page
scan per member). All arithmetic on a name uses fixed-width tuples.
-/
namespace UMP.UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}

def directoryFee (a : Atlas (Node n r N)) (edges : ℕ) :=
  4000 * ((width n r N + a.ring.length + a.volume) * (a.rows.size+1) + edges + 1)

variable [Field F] [DecidableEq F] {m : Memory (Node n r N) F}

def prepare (s : UMP.Selection n) (Z : Finset (Fin r)) (m : Memory (Node n r N) F) :=
  let a := Atlas.ofBook m.book
  let R := Undo.run m
  let c := options (bits s) (bits Z) N
  (Packed.create a c.base m.desk R.1,R.2 + entryFee s Z N + directoryFee a R.1.edges.length)

variable {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}

theorem prepare_spec (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (size : N = 2*n+r) (lo : 2 ≤ j) (hi : j < longLayer r)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (ok : Contact s Z m t j u y) (log : m.log = (Heads.run T N k).1.state.2.map thin)
    (lanes : m.lanes = Heads.lanes (setup s Z N) ds) :
    let z := prepare s Z m
    Fits z.1 s Z t j (ds.map Step2.pivot) ∧ z.2 ≤ 1100000*(n*r) := by
  have big : 2*n ≤ N := by omega
  have v := Atlas.valid ok.book
  have c := scheduleLog_contacts h good big hit
  obtain ⟨table,edges,bill⟩ := freeze_spec ad h good size lo hi hit ok log lanes
  dsimp only [prepare]
  rw [Undo.run_eq,options_eq,Packed.create_eq]
  refine ⟨describe_eq v h good big hit ok.fit table edges,?_⟩
  let a := Atlas.ofBook m.book
  have hr := ad.1
  have nr := dim ad
  have small : j+1 ≤ r := by have := Nat.sqrt_le_self (r-1); unfold longLayer at hi; omega
  have many : a.volume * j ≤ 14*(n*r) := by
    rw [v.volume_eq s Z]
    exact c.src.positive_volume_short size nr lo hi
  have full : a.ring.length ≤ a.volume := v.length_le
  have count : a.ring.length * j ≤ 14*(n*r) := (Nat.mul_le_mul_right _ full).trans many
  have widthCap : width n r N * (j+1) ≤ 14*(n*r) :=
    (Nat.mul_le_mul (show width n r N ≤ 14*n by unfold width; omega) small).trans_eq (by ring)
  have trace : (scheduleLog T N k).1.state = (t,ds) := by rw [hit]; rfl
  have len := (scheduleLog_terminal h good big trace).2.1
  have short : (freeze (width n r N) m).1.edges.length ≤ 2*n := by
    rw [edges,undoSources,List.length_map,survivors,kept]
    exact (List.length_filter_le _ _).trans (by simpa)
  have := CostSets.scatterSet_le s
  have := CostSets.scatterSet_le Z
  have := Nat.le_mul_of_pos_right n hr
  have := Nat.mul_le_mul_left a.volume lo
  rw [directoryFee,v.size,add_mul,add_mul]
  rw [Nat.mul_add a.ring.length j 1,Nat.mul_add a.volume j 1]
  unfold entryFee
  have : width n r N ≤ 14*n := by unfold width;omega
  omega

end UMP.UnitWall
