import UMP.HIDirectTrial
import UMP.HIMergeRankLog

/-!
# Actual phase endpoints and a carried final search

The short phases below are a reference for replacing the search engine.
There are no enumerative branches. The report includes each short phase's
negative call and keeps the data at the last completed basis.
-/

namespace UMP.HI.Face.Stair.Direct
open Finset Dictionary Augment Layers
variable {F : Type} [Field F] [DecidableEq F] {n r a f : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n} {b : Completed A s Z}

structure Output (F : Type) (r n : ℕ) where
  suffixRun : Carry.Report F r n
  shortCalls : ℕ → ℕ

def stages : ℕ → ℕ → {s : Selection n} → {Z : Finset (Fin r)} →
    Stored.Packed F s Z → Output F r n
  | 0,_,s,Z,T => ⟨Carry.drive (r/2+1) s Z T,fun _ => 0⟩
  | f+1,a,_,_,T =>
    let z := phase T a
    let w := stages f (a+1) z.data
    ⟨w.suffixRun, fun d => if d = 2*a+1 then z.calls else w.shortCalls d⟩

def pipeline (A : PairMatrix F r n) :=
  stages (longLayer r - 2) 2 (Carry.prepare A).table

def Account (z : Output F r n) (len : ℕ → ℕ) (a : ℕ) : Prop :=
  (∀ d, z.shortCalls d ≠ 0 →
    (∃ i, a ≤ i ∧ i < longLayer r ∧ d = 2*i+1) ∧
      z.shortCalls d ≤ 1 + Cost.multiplicity r len d) ∧
  z.suffixRun.calls ≤ 1 + (Cost.tail r len).card ∧
  z.suffixRun.calls ≤ r.sqrt+1 ∧
  z.suffixRun.probes ≤ z.suffixRun.calls * (3*(2*n)*r)

omit [Field F] [DecidableEq F] in
theorem Account.prefixing {t : Selection n} {p l : List (Selection n)}
    {z : Output F r n} (h : Account z (lengths t l) a)
    (e : ∀ q, q ≤ l.length → lengths s (p ++ l) q = lengths t l q) :
    Account z (lengths s (p ++ l)) a := by
  refine ⟨?_,?_,h.2.2⟩
  · intro d hd
    obtain ⟨⟨i,lo,hi,rfl⟩,c⟩ := h.1 d hd
    refine ⟨⟨i,lo,hi,rfl⟩,c.trans (Nat.add_le_add_left ?_ _)⟩
    apply card_le_card
    intro q hq
    obtain ⟨m,hit⟩ := mem_filter.mp hq
    have le : q ≤ l.length := by
      by_contra! gt
      rw [lengths_outside _ _ _ gt] at hit
      omega
    exact mem_filter.mpr ⟨m,(e q le).trans hit⟩
  · refine h.2.1.trans (Nat.add_le_add_left (card_le_card ?_) _)
    intro q hq
    obtain ⟨m,hit⟩ := mem_filter.mp hq
    have le : q ≤ l.length := by
      by_contra! gt
      rw [lengths_outside _ _ _ gt,Nat.zero_mul] at hit
      obtain ⟨_,_⟩ := mem_Icc.mp m
      omega
    exact mem_filter.mpr ⟨m,by rwa [e q le]⟩

theorem stages_spec (rd : Ready A a s) {P : Stored.Packed F s Z}
    (good : Stored.unpack P = fundamental b) (room : a + f = longLayer r) :
    let z := stages f a P
    z.suffixRun.toSnapshot.valid A ∧
      ∃ l, Route A s l z.suffixRun.last ∧ Account z (lengths s l) a := by
  induction f generalizing a s Z with
  | zero =>
    obtain ⟨tail,val,_,count,tests⟩ := Carry.drive_spec (f := r/2+1) b good (by omega)
    have big : r ≤ (2*a+1)*(2*a+1) := by rw [Nat.add_zero] at room; rw [room]; exact longLayer_large r
    have lim := (tail.long_count rd big).2
    have nlong := tail.long_budget rd big (b := s) (pre := []) rfl
    rw [List.nil_append] at nlong
    rw [stages]
    refine ⟨val,_,tail,fun _ h => (h rfl).elim,?_,?_,tests⟩
    · exact count.trans_le (by omega)
    · exact count.trans_le (by omega)
  | succ f ih =>
    obtain ⟨⟨h,update⟩,p,calls,seg,_,_,idx⟩ := phase_spec rd good
    obtain ⟨val,l,tail,paid⟩ := ih seg.ready update (by omega)
    have full := seg.join tail
    have prev := paid.prefixing (s := s) (p := p)
      (fun q le => by rw [idx,ite_eq_right (by omega)])
    have cap := full.capacity
    change 2 * (s.card + (p ++ l).length) ≤ r at cap
    rw [List.length_append] at cap
    have mult : p.length ≤ Cost.multiplicity r (lengths s (p ++ l)) (2*a+1) := by
      have sub : Icc (l.length+1) (l.length+p.length) ⊆
          (Icc 1 r).filter (fun q => lengths s (p ++ l) q = 2*a+1) := by
        intro q m
        obtain ⟨lo,hi⟩ := mem_Icc.mp m
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by rw [idx,ite_eq_left ⟨lo,hi⟩]⟩
      exact le_trans (by rw [Nat.card_Icc]; omega) (card_le_card sub)
    rw [stages]
    refine ⟨val,_,full,?_,prev.2⟩
    intro d hd
    dsimp only at hd ⊢
    split at hd
    · next e =>
      subst d
      rw [ite_eq_left rfl,calls]
      exact ⟨⟨a,le_rfl,by omega,rfl⟩,by omega⟩
    · next e =>
      obtain ⟨⟨i,lo,hi,eq⟩,le⟩ := prev.1 _ hd
      rw [ite_eq_right e]
      exact ⟨⟨i,by omega,hi,eq⟩,le⟩

theorem pipeline_spec (A : PairMatrix F r n) :
    let z := pipeline A
    Optimal A z.suffixRun.last ∧ z.suffixRun.toSnapshot.valid A ∧
      ∃ l, Route A ∅ l z.suffixRun.last ∧ Account z (lengths ∅ l) 2 := by
  obtain ⟨⟨h,good⟩,rd,join⟩ := Carry.prepare_spec A
  obtain ⟨val,l,run,paid⟩ := stages_spec (f := longLayer r-2) rd good (by unfold longLayer; omega)
  exact ⟨run.optimal,val,_,join run,paid.prefixing (fun _ => Route.lengths_prefix
    (Carry.prepare_last A))⟩

end UMP.HI.Face.Stair.Direct
