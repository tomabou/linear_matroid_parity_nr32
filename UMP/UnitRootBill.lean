import UMP.UnitRootMachine
import UMP.UnitRootSize

/-! # Correctness and scalar work of the actual root sweep -/
namespace UMP.UnitRoot
open UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}
open HI.Face.Stair HI.Face.Stair.Layout
variable {o : WallOutput s Z t j} {g b : ShellGroup s Z t j} {u : ↥(maxima s Z t j)}
open Stream.Bands
variable {z : Token n r N}
open Root.UnitStep Root.UnitStep.Stack
open scoped symmDiff
variable [DecidableEq F] {U : Book n r N}
variable {q d : ℕ} (seed : Rect.Seed F q d) (hq : 2 ≤ q) {C δ : ℝ}

namespace Linked
variable (v : Linked h t j ps B D o)
include v

theorem visit_spec (rate : Rate seed hq C δ) (pos : 0 < C)
    (ad : Admissible A) (small : j+1 ≤ r)
    (area : Tower.bill (Levels o) (j+1) ≤ 324*(2*n)*r)
    (probes : (result o ps).visits ≤ 324*(2*n)*r) :
    let U := book B D j Z
    let z := visit seed hq B D U j
    let out := comparison B D U j
    z.1 = out ∧ (z.2:ℝ) ≤
      (20000000+54*C*(4*(r:ℝ))^δ)*↑(700*(n*r))*UnitBand.multiple out.pivots.length ∧
    2*out.pivots.length ≤ r := by
  let U := book B D j Z
  let P := 700*(n*r)
  have hr := ad.1
  have hn : 0 < n := by have := dim ad; omega
  have root : r ≤ P := by have := Nat.le_mul_of_pos_left r hn; unfold P; omega
  have total : Tower.bill (Number U) (j+1) ≤ P := by
    rw [UnitBand.bill_eq (B' := Levels o) v.equiv]
    rw [Nat.mul_assoc 324,Nat.mul_assoc 2] at area
    exact area.trans (by unfold P; omega)
  have bound : (queries U j).length ≤ P := by
    have := (Nat.mul_le_mul_left 2 v.private_queries.2).trans
      ((Tower.top_le (Number U) j).trans total)
    change 2*(queries U j).length ≤ P at this
    omega
  have paid : (comparison B D U j).visits ≤ P := by
    rw [v.visits]
    rw [Nat.mul_assoc 324,Nat.mul_assoc 2] at probes
    unfold P
    omega
  simp only [visit_eq]
  exact UnitBand.pricedRun_spec F (Number U) (bottom B U j) (upper B U j) (enumerate U)
    seed hq (numberAt U) rate pos (enumeration U) (numbering_inj U) (j+1)
    (queries U j) v.private_queries.1 (matrix B D j) (hr.trans_le root)
    (small.trans root) total bound v.count_source root (Nat.succ_pos j) paid

theorem machine_spec (rate : Rate seed hq C δ) (pos : 0 < C)
    (ad : Admissible A) (size : N = 2*n+r) (lo : 2 ≤ j) (hi : j < longLayer r)
    (count : Fintype.card (Item o) ≤ 5*n)
    (area : Tower.bill (Levels o) (j+1) ≤ 324*(2*n)*r)
    (probes : (result o ps).visits ≤ 324*(2*n)*r) :
    let z := machine seed hq B D s Z j
    z.1 = result o ps ∧ (z.2:ℝ) ≤ rootPrice C δ n r * UnitBand.multiple (result o ps).gains := by
  have small : j+1 ≤ r := by have := Nat.sqrt_le_self (r-1); unfold longLayer at hi; omega
  obtain ⟨eq,fee,cnt⟩ := v.visit_spec seed hq rate pos ad small area probes
  have setup := v.layout_bound ad size lo hi (v.tokens_count.trans_le count)
  have decode := v.read_bill ad size lo hi _ cnt
  have bound := machine_price pos setup decode fee
  rw [v.gains] at bound
  rw [machine_eq,eq]
  exact ⟨v.read_eq,bound⟩

end Linked
end UMP.UnitRoot
