import UMP.HIRecordedPhase
import UMP.HIMergeRankLog

/-!
# Conditional pipeline from the numerical prefix to the carried suffix

Short openings use the logged scheduler exactly once per layer. The long
suffix includes its final negative test. All statistics are observations
of this run. The list of gains in the specification is a proof witness.
-/

namespace UMP.HI.Face.Stair.Logged
open Finset Dictionary Augment Layers

variable {F : Type} [Field F] [DecidableEq F] {n r a f : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n} {T : Stored.Packed F s Z}
    {make : Builder F n r}

structure Summary (F : Type) (n r : ℕ) where
  suffixRun : Carry.Report F r n
  openings : ℕ
  tests : ℕ
  records : ℕ
  visits : ℕ

def Summary.add (z : Summary F n r) (p : End F n r) : Summary F n r :=
  ⟨z.suffixRun,z.openings+1,p.tests+z.tests,p.records+z.records,p.visits+z.visits⟩

def stages (make : Builder F n r) :
    ℕ → ℕ → {s : Selection n} → {Z : Finset (Fin r)} → Stored.Packed F s Z → Summary F n r
  | 0,_,s,Z,T => ⟨Carry.drive (r/2+1) s Z T,0,0,0,0⟩
  | f+1,a,_,_,T =>
    let p := compressedPhase make T a
    (stages make f (a+1) p.data).add p

def pipeline (make : Builder F n r) (A : PairMatrix F r n) :=
  stages make (longLayer r - 2) 2 (Carry.prepare A).table

/-- Counts of tests, recorded insertions and root visits, kept separate
from each other and from the eventual count of RAM instructions. -/
structure Account (z : Summary F n r) (f : ℕ) (len : ℕ → ℕ) : Prop where
  openings : z.openings = f
  tests : z.tests ≤ f*(3*(2*n)*r)
  records : z.records ≤ f*(2*n)
  visits : z.visits ≤ f*(324*(2*n)*r)
  calls : z.suffixRun.calls ≤ 1 + (Cost.tail r len).card
  probes : z.suffixRun.probes ≤ z.suffixRun.calls * (3*(2*n)*r)

omit [Field F] [DecidableEq F] in
theorem Account.prefixing {t : Selection n} {p l : List (Selection n)}
    {z : Summary F n r} (h : Account z f (lengths t l))
    (e : ∀ q, q ≤ l.length → lengths s (p ++ l) q = lengths t l q) :
    Account z f (lengths s (p ++ l)) := by
  refine {h with calls := h.calls.trans (Nat.add_le_add_left (card_le_card ?_) _)}
  intro q hq
  obtain ⟨m,hit⟩ := mem_filter.mp hq
  have le : q ≤ l.length := by
    by_contra! gt
    rw [lengths_outside _ _ _ gt,Nat.zero_mul] at hit
    obtain ⟨_,_⟩ := mem_Icc.mp m
    omega
  exact mem_filter.mpr ⟨m,by rwa [e q le]⟩

theorem stages_spec (build : Provides A make)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (lo : 2 ≤ a) (size : a + f = longLayer r) :
    let z := stages make f a T
    z.suffixRun.toSnapshot.valid A ∧
      ∃ l, Route A s l z.suffixRun.last ∧ Account z f (lengths s l) := by
  induction f generalizing a s Z with
  | zero =>
    obtain ⟨tail,val,_,count,tests⟩ := Carry.drive_spec (f := r/2+1) h good (by omega)
    have big : r ≤ (2*a+1)*(2*a+1) := by rw [Nat.add_zero] at size; rw [size]; exact longLayer_large r
    have lim := tail.long_budget rd big (b := s) (pre := []) rfl
    rw [List.nil_append] at lim
    rw [stages]
    exact ⟨val,_,tail,rfl,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,count.trans_le (by omega),tests⟩
  | succ f ih =>
    obtain ⟨tests,records,closed,g,update⟩ := compressedPhase_spec build h good rd lo (by omega)
    obtain ⟨_,_,_,visits,p,_,seg,idx⟩ := closed
    obtain ⟨val,l,tail,paid⟩ := ih g update seg.ready (by omega) (by omega)
    have prev := paid.prefixing (s := s) (p := p)
      (fun q le => by rw [idx,ite_eq_right (by omega)])
    rw [stages]
    refine ⟨val,_,seg.join tail,congrArg Nat.succ paid.openings,?_,?_,?_,prev.calls,prev.probes⟩
    · rw [Nat.succ_mul,Nat.add_comm (f * _)]
      exact Nat.add_le_add tests prev.tests
    · rw [Nat.succ_mul,Nat.add_comm (f * _)]
      exact Nat.add_le_add records prev.records
    · rw [Nat.succ_mul,Nat.add_comm (f * _)]
      exact Nat.add_le_add visits prev.visits

theorem pipeline_spec (build : Provides A make) :
    let z := pipeline make A
    Optimal A z.suffixRun.last ∧ z.suffixRun.toSnapshot.valid A ∧
      ∃ l, Route A ∅ l z.suffixRun.last ∧ Account z (longLayer r - 2) (lengths ∅ l) := by
  obtain ⟨⟨h,good⟩,rd,join⟩ := Carry.prepare_spec A
  obtain ⟨val,l,run,paid⟩ := stages_spec (f := longLayer r-2) build h good rd le_rfl
    (by unfold longLayer; omega)
  exact ⟨run.optimal,val,_,join run,paid.prefixing (fun _ => Route.lengths_prefix
    (Carry.prepare_last A))⟩

omit [Field F] [DecidableEq F] in
theorem Account.search {z : Summary F n r} {len : ℕ → ℕ}
    (h : Account z (longLayer r - 2) len) :
    (((z.tests + z.suffixRun.probes + z.visits : ℕ) : ℝ)) ≤
      327 * (↑(2*n) : ℝ) * r * Cost.searchBudget r len := by
  let m := 1 + (Cost.short r).card + (Cost.tail r len).card
  have calls : longLayer r - 2 + z.suffixRun.calls ≤ m := by
    have := h.calls
    have := short_openings r
    unfold m
    omega
  have test : z.tests + z.suffixRun.probes ≤ m * (3*(2*n)*r) := by
    refine (Nat.add_le_add h.tests h.probes).trans ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ calls
  have rows : z.visits ≤ m * (324*(2*n)*r) :=
    h.visits.trans (Nat.mul_le_mul_right _ (by omega))
  have bound : z.tests + z.suffixRun.probes + z.visits ≤ 327*(2*n)*r*m :=
    (Nat.add_le_add test rows).trans_eq (by ring)
  unfold Cost.searchBudget
  unfold m at bound
  exact_mod_cast bound

theorem pipeline_search (build : Provides A make) :
    let z := pipeline make A
    ∃ l, Route A ∅ l z.suffixRun.last ∧ z.openings = longLayer r-2 ∧
      z.records ≤ (longLayer r-2)*(2*n) ∧
      ((z.tests + z.suffixRun.probes + z.visits : ℕ) : ℝ) ≤
        327 * (↑(2*n) : ℝ) * r * Cost.searchBudget r (lengths ∅ l) := by
  obtain ⟨_,_,l,run,obs⟩ := pipeline_spec build
  exact ⟨l,run,obs.openings,obs.records,obs.search⟩

end UMP.HI.Face.Stair.Logged
