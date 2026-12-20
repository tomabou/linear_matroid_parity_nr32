import UMP.RootVisitsCursor
import UMP.RootVisitsRun

/-! # Materializing active masks once per numerical snapshot

Count one first-nonzero search per target on the initial table and on
every committed table, including the last. All failed requests between
two commits can use the same mask. The cost below counts the coordinates
inspected by these searches, separately from the recursive sweep.
-/
namespace UMP.Root.UnitStep.Stack
open Cursor
variable {R S T M F V : Type} [Field F] [DecidableEq F]

def snapshots (d : Device R S T M) : M → List (Path R T) → List (M × Bool)
  | m, [] => [(m,true)]
  | m, ((i,j),t)::ps => (m,true)::snapshots d (d.commit m i j t) ps

theorem snapshots_count (d : Device R S T M) (m : M) (ps : List (Path R T)) :
    (snapshots d m ps).filter Prod.snd = snapshots d m ps ∧
      (snapshots d m ps).length = ps.length + 1 := by
  induction ps generalizing m with
  | nil => simp [snapshots]
  | cons p ps ih =>
    rcases p with ⟨⟨i,j⟩,t⟩
    simp [snapshots,(ih _).1,(ih _).2]

variable [DecidableEq R] {d : Device R S T M} {record : M → R → R → T → S → Prop}
    {qs : List (R × R)} {m : M} {s : Registry R S} {z : Run R S T M}

theorem Audit.all_snapshots (h : Audit d record qs m s z)
    (xs : List V) (col : M → V → F) (live : M → Bool)
    (exactLive : ∀ m, (xs.find? (nz (col m))).isSome = live m)
    (safe : ∀ m i j t s, record m i j t s → ∀ rest, Gap xs rest (col m) →
      Gap xs rest (col (d.commit m i j t)))
    (rest : List V) (gap : Gap xs rest (col m)) :
    (observe col rest (snapshots d m z.pivots)).1 =
      (snapshots d m z.pivots).map (live ∘ Prod.fst) := by
  induction h generalizing rest with
  | done =>
    simp only [snapshots,observe,gap.hit,exactLive,List.map_cons,List.map_nil,
      Function.comp_apply]
  | miss _ _ _ _ ih => exact ih _ gap
  | hit _ _ _ _ saved _ ih =>
    simp only [snapshots,observe,gap.hit,exactLive,List.map_cons,Function.comp_apply,
      ih _ (safe _ _ _ _ _ saved _ gap.advance)]

namespace Tower
variable (F) {U : Type} (B : ℕ → Type) [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (order : ∀ j, List (B j))

theorem source_capacity (k : ℕ) :
    let b := build F B x y order k
    ∀ m ps n, Steps b.d b.chain m ps n → 2*ps.length ≤ Fintype.card (B 0) := by
  induction k with
  | zero =>
    intro b m ps n run
    exact ((origin_model F (B 0)).history run).capacity
  | succ k ih =>
    intro b m ps n run
    change List (Path (B (k+1)) (Path (B k) (build F B x y order k).T)) at ps
    simp only [b,build,lift] at run
    have h := ih _ _ _ run.lower
    rw [List.length_map] at h
    exact h

variable (k : ℕ) (qs : List (B k × B k)) (m : (build F B x y order k).M)

def monitor (j : Fin k) (u : B (j.val+1)) :=
  let b := build F B x y order k
  let v := view F B x y order k j.val j.isLt
  let z := phase b.d qs m
  observe (fun n => (v n u).1) (order j.val) (snapshots b.d m z.pivots)

theorem monitor_spec (covers : ∀ j, j < k → ∀ u, u ∈ order j)
    (j : Fin k) (u : B (j.val+1)) :
    let b := build F B x y order k
    let v := view F B x y order k j.val j.isLt
    let z := phase b.d qs m
    let out := monitor F B x y order k qs m j u
    out.1 = (snapshots b.d m z.pivots).map (fun p => (v p.1 u).2) ∧
      out.2 ≤ (order j.val).length + (z.pivots.length + 1) := by
  intro b v z out
  have run := observed_phase F B x y order k covers qs m
  refine ⟨run.all_snapshots _ _ _ (view_exact F B x y order k j.val j.isLt u)
    (view_safe F B x y order k j.val j.isLt u) _ ⟨[],rfl,by simp⟩,?_⟩
  have pay := observe_price (fun n => (v n u).1) (order j.val) (snapshots b.d m z.pivots)
  rw [(snapshots_count _ _ _).1,(snapshots_count _ _ _).2] at pay
  exact pay

end Tower
end UMP.Root.UnitStep.Stack

namespace UMP.HI.Face.Stair.Layout
open Finset Root.UnitStep.Stack Shell.Chain

variable {I W F : Type} [Fintype I] [LinearOrder I] [Field F] [DecidableEq F]
    {n r a : ℕ} {L start tip : I → ℕ} {m : Menu I n} {g : Fin n → I}
    {x : I → Selection n → W → F} {B : Table I (W → F) F r}
    {A : PairMatrix F r n} {s : Selection n}

/-- The first term counts all probes of the recursive comparisons. The
second counts all coordinate probes needed to materialize each successive
activity mask with persistent cursors. They use the very same pivots. -/
theorem band_masks (cap : ∀ i, start i + L i ≤ 2*a+1) (ha : Admissible A)
    (ind : Independent A s)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (grade : Complementary (2*a+1) (stage start (2*a+1)) B)
    (skew : ∀ u v, B u v = -B v u) (Z : Finset (Fin r)) :
    let b := bandStack F L m start tip a Z
    let R := Band L m start tip a Z
    let qs := centralPairs L m start tip a Z
    let D := table B x L m
    let z := bandSweep start tip a Z D
    let probe := Tower.monitor F R low high (bandOrder L m start tip a Z) (a+1)
      qs (b.load D fun _ => true)
    z.visits ≤ 324*(2*n)*r ∧
      (∑ j, ∑ u, (probe j u).2) ≤ 41*(2*n)*r := by
  intro b R qs D z probe
  obtain ⟨_,_,steps,_,_,cost⟩ := bandSweep_spec cap ha ind P Q grade skew Z
  refine ⟨cost,?_⟩
  let order := bandOrder L m start tip a Z
  have cap' : 2*z.pivots.length ≤ Fintype.card (R 0) :=
    Tower.source_capacity F R low high order (a+1) _ _ _ steps
  have hr : Fintype.card (R 0) ≤ r := by simpa [R,Band] using card_le_univ Z
  have pos := ha.1
  have atMost : z.pivots.length + 1 ≤ r := by omega
  have hn : r ≤ 2*n := by
    have h := Matrix.rank_le_card_width A
    rw [ha.2] at h
    simpa [Nat.mul_comm] using h
  have bits : ∀ i, tip i ≤ 1 := fun i => (P i).bt
  let c := basic (L := L) (m := m) (tip := tip) (r := r) start a
  let e := other (L := L) (m := m) (tip := tip) start a
  obtain ⟨ar,wd⟩ := panel_area ind P Q a start
  have pay : (∑ j, ∑ u, (probe j u).2) ≤
      (∑ j, (strips a c j).card * (strips a e j).card) +
      (∑ j, ((strips a c j).card + (strips a e j).card)) * r := by
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have len : (order j.val).length ≤ Fintype.card (R j.val) :=
      (bandOrder_spec L m start tip a Z j.val).1.length_le_card
    have each (u : R (j.val+1)) : (probe j u).2 ≤ Fintype.card (R j.val) + r :=
      (Tower.monitor_spec F R low high order (a+1) qs (b.load D fun _ => true)
        (fun k _ => (bandOrder_spec _ _ _ _ _ _ k).2) j u).2.trans (Nat.add_le_add len atMost)
    obtain ⟨area,width⟩ := band_strip (m := m) cap bits Z j
    refine (sum_le_sum (fun u _ => each u)).trans ?_
    rw [sum_const,card_univ,smul_eq_mul,Nat.mul_add,Nat.mul_comm _ (Fintype.card (R j.val))]
    exact Nat.add_le_add area (Nat.mul_le_mul_right _ width)
  have width : 6*r + 5*(2*n) ≤ 11*(2*n) := by omega
  exact (pay.trans (Nat.add_le_add ar (Nat.mul_le_mul_right r (wd.trans width)))).trans_eq
    (by ring)

end UMP.HI.Face.Stair.Layout
