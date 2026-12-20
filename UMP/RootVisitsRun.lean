import UMP.RootVisitsArea
import UMP.RootVisitsOrder
import UMP.RootVisitsTrace

/-! # One sweep on the physical bands for any odd distance -/

namespace UMP.HI.Face.Stair.Layout
open Root.UnitStep.Stack Shell.Chain Finset
variable {I W : Type} [Fintype I] [LinearOrder I] {n r : ℕ}

def bandStack (F : Type) [Field F] [DecidableEq F] (L : I → ℕ) (m : Menu I n)
    (start tip : I → ℕ) (a : ℕ) (Z : Finset (Fin r)) :=
  Tower.build F (Band L m start tip a Z) low high (bandOrder L m start tip a Z) (a+1)

variable {F : Type} [Field F] [DecidableEq F]
    {L start tip : I → ℕ} {m : Menu I n} {a : ℕ} {Z : Finset (Fin r)}

theorem bandSound (cap : ∀ i, start i + L i ≤ 2*a+1) :
    Tower.Sound a (a+1) (height start (2*a+1)) (bandStack F L m start tip a Z)
      (Tower.bill (Band L m start tip a Z) (a+1)) :=
  Tower.sound F (Band L m start tip a Z) low high (bandOrder L m start tip a Z)
    (low_grade cap) (high_grade cap)
    (fun j _ => bandOrder_spec _ _ _ _ _ _ j) _ le_rfl

def bandSweep (start tip : I → ℕ) (a : ℕ) (Z : Finset (Fin r))
    (D : Matrix (Cell L m r) (Cell L m r) F) :=
  let b := bandStack F L m start tip a Z
  phase b.d (centralPairs L m start tip a Z) (b.load D fun _ => true)

variable {g : Fin n → I} {x : I → Selection n → W → F}
    {B : Table I (W → F) F r} {A : PairMatrix F r n} {s : Selection n}

/-- This theorem counts visits, including failed queries. The matrix,
row lists, engine and output are shared between the cost and the proof
of termination at a residual without a central candidate. -/
theorem bandSweep_spec (cap : ∀ i, start i + L i ≤ 2*a+1) (ha : Admissible A)
    (ind : Independent A s)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (grade : Complementary (2*a+1) (stage start (2*a+1)) B)
    (skew : ∀ u v, B u v = -B v u) (Z : Finset (Fin r)) :
    let b := bandStack F L m start tip a Z
    let qs := centralPairs L m start tip a Z
    let D := table B x L m
    let z := bandSweep start tip a Z D
    let E := applyAll a b.grid D z.pivots
    b.mask (b.load D fun _ => true) = (fun _ => true) ∧
      (z.pivots.map Prod.fst).Sublist qs ∧
      Steps b.d b.chain (b.load D fun _ => true) z.pivots z.table ∧
      b.rel E z.table ∧ (¬ ∃ p, Candidate (Minor b.grid a E (b.base z.table)) qs p) ∧
      z.visits ≤ 324*(2*n)*r := by
  intro b qs D z E
  have h := bandSound (F := F) (Z := Z) (m := m) (tip := tip) cap
  have neg : ∀ u v, D u v = -D v u :=
    fun u v => full_skew skew (locate x u) (locate x v)
  obtain ⟨mask,sub,steps,rel,stop,pay⟩ :=
    h.listed D (physical_grade x cap grade) neg (fun _ => true) qs
  exact ⟨mask,sub,steps,rel,stop,pay.trans (admissible_bill cap ha ind P Q Z)⟩

/-- On the same run, keep returned class maps, pivot order and all
previously valid empty prefixes at each level, including deep hits. -/
theorem bandSweep_trace (start tip : I → ℕ) (a : ℕ) (Z : Finset (Fin r))
    (D : Matrix (Cell L m r) (Cell L m r) F) :
    let b := bandStack F L m start tip a Z
    let obs := Tower.Observed F (Band L m start tip a Z) low high
      (bandOrder L m start tip a Z) (a+1)
    Audit b.d obs (centralPairs L m start tip a Z) (b.load D fun _ => true)
      (id,b.d.init) (bandSweep start tip a Z D) :=
  Tower.observed_phase F _ _ _ _ _ (fun j _ => (bandOrder_spec _ _ _ _ _ _ j).2) _ _

end UMP.HI.Face.Stair.Layout
