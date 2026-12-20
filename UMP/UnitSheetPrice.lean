import UMP.UnitSheetsEq
import UMP.UnitPaths

/-!
# Scalar scan charges and the lengths of the actual histories

A history has one entry per length, including length zero. Its link
lists never exceed the physical domain. The upper edge lists are
charged using the stored page sizes, once over all requested lengths.
-/
namespace UMP.UnitWall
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
open Shell.Chain Shell.Chain.Probe
variable {m : ℕ}
open Stream
attribute [local instance] Join.fiberEq Join.fiberHash

section
omit [Field F]
theorem drive_width {d : ℕ} (c : Position m → Fin d) (es : ℕ → List (Fin d × Fin d))
    (g : Position m → ℕ) (p b l : ℕ) :
    let z := Front.drive c es (Scatter.ids (Scatter.index g p b l) p b l) p l
    z.tape.history.length = l+1 ∧ ∀ a ∈ z.tape.history, a.length ≤ 2*m+2 := by
  let ids := Scatter.ids (Scatter.index g p b l) p b l
  have size (x : ℕ) : (ids x).length ≤ 2*m+2 := by
    let K := Scatter.key p b l
    have eq : ids x = bin (K ∘ g) (2*l+1) (positions m) (K x) := rfl
    rw [eq]
    by_cases lt : K x < 2*l+1
    · simp only [bin,Bands.Buckets.lookup _ _ _ lt]
      apply (List.length_filter_le _ _).trans
      simp [Probe.positions,two_mul]; omega
    rw [beyond (le_of_not_gt lt)]; exact Nat.zero_le _
  suffices ∀ k, let a := (Front.drive c es ids p k).tape.history
                a.length = k+1 ∧ ∀ u ∈ a, u.length ≤ 2*m+2 from this l
  intro k
  induction k with
  | zero => simp [Front.drive,Tape.history]
  | succ i ih =>
    let past := Front.drive c es ids p i
    let ys := past.tape.now.map Prod.fst
    let z := Front.consume c ys (Front.build (es i))
    let next := (ids (p+i+1)).filterMap fun x => (z.1.get (c (Probe.swap x))).map (x,·)
    change (next::past.tape.history).length = _ ∧ ∀ u ∈ next::past.tape.history, _
    constructor
    · rw [List.length_cons,ih.1]
    intro u mu
    rcases List.mem_cons.mp mu with rfl|m
    · exact (List.length_filterMap_le _ _).trans (size _)
    exact ih.2 _ m

theorem current_sum (l : ℕ) (ps : Sweep.Pages m) :
    (∑ i ∈ range l, (Sweep.current (ps.drop (l-(i+1)))).length) ≤ Sweep.size ps := by
  induction l generalizing ps with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have e (i) : ps.drop (l+1-(i+1)) =
        (if i < l then ps.tail.drop (l-(i+1)) else ps) := by
      split
      · rw [← List.drop_one,List.drop_drop,show 1+(l-(i+1)) = l+1-(i+1) by omega]
      rw [show l+1-(i+1) = 0 by omega,List.drop_zero]
    have f : (∑ i ∈ range l, (Sweep.current (ps.drop (l+1-(i+1)))).length) =
        ∑ i ∈ range l, (Sweep.current (ps.tail.drop (l-(i+1)))).length :=
      sum_congr rfl fun i m => by rw [e,ite_eq_left (mem_range.mp m)]
    rw [f,Nat.sub_self,List.drop_zero]
    apply (Nat.add_le_add_right (ih ps.tail) _).trans
    cases ps with
    | nil => exact le_rfl
    | cons a l => simp [Sweep.size,Sweep.current]; omega
end

namespace Here
variable [DecidableEq F] {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here h t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem estimate :
    let H := B.atlas.set p
    let f := Stream.frame s Z t j H prev
    let l := limit s Z t j H
    let m := (Records.table s Z t j H prev).length
    let z := histories B D p m
    z.price l ≤ 50000*((l+1)*(2*m+2) +
      (Join.finalTapes s Z t j H prev (ds.map Step2.pivot) f (Bands.prepare f l)).2) := by
  simp only [Sheets.price,w.front h good big hit,w.back h good big hit,Join.finalTapes]
  apply Nat.mul_le_mul_left
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  apply le_trans _ (Nat.le_add_right _ _)
  apply le_trans _ (Nat.le_add_right _ _)
  apply le_trans _ (Nat.le_add_right _ _)
  apply Nat.add_le_add_right
  simp only [Join.fusedFront]
  exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

end Here
end UMP.UnitWall
