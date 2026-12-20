import UMP.HIShortPass

/-! # A sequence of short passes on the actual changing solution -/

namespace UMP.HI.Adaptive
open Layers Candidates Dictionary Reverse
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r n a k : ℕ} {s : UMP.Selection n}
  {A : PairMatrix F r n}

def Trace.thenRun (p q : Trace n) : Trace n :=
  ⟨p.path ++ q.path,q.answer,p.runs+q.runs,p.pairs+q.pairs,p.contacts+q.contacts,
    p.tests+q.tests,q.recovery,p.gaussian+q.gaussian⟩

theorem Measured.join {p q : Trace n} (a : Measured r p) (b : Measured r q) :
    Measured r (p.thenRun q) := by
  simp only [Measured,Trace.thenRun,add_mul]
  exact ⟨Nat.add_le_add a.1 b.1,Nat.add_le_add a.2.1 b.2.1,Nat.add_le_add a.2.2 b.2.2⟩

def shortRun (A : PairMatrix F r n) : ℕ → ℕ → UMP.Selection n → Trace n
  | 0,_,s => stop s
  | f+1,a,s =>
    if skip r a s then stop s
    else
      let p := shortPass A a s
      p.thenRun (shortRun A f (a+1) p.answer)

omit [DecidableEq F] in
theorem ShortSpec.join {f : ℕ} {p q : Trace n}
    (hp : ShortSpec A s a 1 p) (hq : ShortSpec A p.answer (a+1) f q) :
    ShortSpec A s a (f+1) (p.thenRun q) := by
  refine ⟨?_,hp.measured.join hq.measured,?_,?_,?_⟩
  · rw [show a+(f+1) = a+1+f by omega]
    refine ⟨hq.segment.ready,?_,?_⟩
    · have cp : p.answer.card = s.card + p.path.length := hp.segment.count
      have cq : q.answer.card = p.answer.card + q.path.length := hq.segment.count
      simp only [Trace.out,Trace.thenRun,List.length_append,cq,cp,add_assoc]
    · intro l u h
      simp only [Trace.out,Trace.thenRun,List.append_assoc]
      exact hp.segment.join (hq.segment.join h)
  · change p.runs + q.runs ≤ f+1
    exact (Nat.add_le_add hp.count hq.count).trans_eq (Nat.add_comm _ _)
  · intro h
    change p.contacts + q.contacts = 0 at h
    exact Nat.add_eq_zero_iff.mpr ⟨hp.clean (by omega),hq.clean (by omega)⟩
  · intro inst
    have bp := hp.bound (_inst := inst)
    simp only [window,Nat.add_zero] at bp
    rw [window]
    exact Nat.add_le_add bp hq.bound

theorem short_spec (f : ℕ) (ha : 1 ≤ a) (hs : Ready A a s) :
    ShortSpec A s a f (shortRun A f a s) := by
  induction f generalizing s a with
  | zero =>
    exact ⟨⟨hs,rfl,fun h => h⟩,measured_stop _,le_rfl,fun _ => rfl,fun {_} => le_rfl⟩
  | succ f ih =>
    rw [shortRun]
    split
    · next h =>
      have ho := hs.optimal h
      have rd : Ready A (a+f.succ) s :=
        ⟨ho.1,fun t gt => ((optimal_iff_no_gain ho.1).mp ho ⟨t,gt⟩).elim⟩
      exact ⟨⟨rd,rfl,fun g => g⟩,measured_stop _,Nat.zero_le _,fun _ => rfl,
        fun {_} => Nat.zero_le _⟩
    · have p := pass_spec ha hs
      exact p.join (ih (by omega) p.segment.ready)

end UMP.HI.Adaptive
