import UMP.UnitRootBill
import UMP.UnitPostCost

/-! # One charged read of a short search hit, from the diary to the final mask -/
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
open Stream
variable {m : Memory (Node n r N) F} {T : Stored.Packed F s Z}
    {u y : Node n r N} {ds : List (Step2 (Node n r N))} {k : ℕ}

def solveHit (s : UMP.Selection n) (Z : Finset (Fin r))
    (m : Memory (Node n r N) F) (j : ℕ) :=
  let z := prepare s Z m
  let data := stock z.1
  let out := machine seed hq z.1 data.1 s Z j
  (out.1,z.2+data.2+out.2+100)

def targetHit (s : UMP.Selection n) (Z : Finset (Fin r))
    (t : State (Node n r N) F) (j : ℕ) (ps : List (Pivot (Node n r N))) :=
  result (Prune.integratedHit s Z t j ps).1.1 ps

private theorem linked (ad : Admissible A) (size : N = 2*n+r)
    (lo : 2 ≤ j) (hi : j < longLayer r) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (fit : UnitWall.Fits B s Z t j (ds.map Step2.pivot)) :
    let log := ds.map Step2.pivot
    Linked h t j log B (stock B).1 (Prune.integratedHit s Z t j log).1.1 ∧
    (stock B).2 ≤ 3000000000000*(n*r) := by
  have big : 2*n ≤ N := by omega
  obtain ⟨rel,_,valid,paid⟩ := stock_spec h good big hit fit ad size lo hi
  let w : Placed h t j (ds.map Step2.pivot) B := ⟨fit,scheduleLog_contacts h good big hit⟩
  refine ⟨⟨w,valid,?_⟩,paid⟩
  intro p k
  have cur := rel _ (w.known p) k
  rw [(w.top p).2] at cur
  exact cur

theorem solveHit_spec (rate : Rate seed hq C δ) (pos : 0 < C) (ad : Admissible A)
    (size : N = 2*n+r) (lo : 2 ≤ j) (hi : j < longLayer r)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (ok : UnitSearch.Contact s Z m t j u y) (log : m.log = (Heads.run T N k).1.state.2.map thin)
    (lanes : m.lanes = Heads.lanes (setup s Z N) ds) :
    let z := solveHit seed hq s Z m j
    let out := targetHit s Z t j (ds.map Step2.pivot)
    z.1 = out ∧ (z.2:ℝ) ≤ 3100000000000*(n:ℝ)*r + rootPrice C δ n r * UnitBand.multiple out.gains := by
  have big : 2*n ≤ N := by omega
  obtain ⟨fit,a⟩ := prepare_spec ad h good size lo hi hit ok log lanes
  obtain ⟨v,b⟩ := linked ad size lo hi h good hit fit
  obtain ⟨count,area,probes⟩ := physical_sizes h good big hit ad v.valid
  obtain ⟨eq,w⟩ := v.machine_spec seed hq rate pos ad size lo hi count area probes
  have overhead : (prepare s Z m).2 + (stock (prepare s Z m).1).2 + 100 ≤
      3100000000000*(n*r) := by
    have nr := Nat.mul_pos (show 0 < n by have := ad.1; have := dim ad; omega) ad.1
    omega
  dsimp only [solveHit,targetHit]
  refine ⟨eq,?_⟩
  have x := Nat.cast_le (α := ℝ) |>.mpr overhead
  push_cast at x ⊢
  linarith only [w,x]

end UMP.UnitRoot
