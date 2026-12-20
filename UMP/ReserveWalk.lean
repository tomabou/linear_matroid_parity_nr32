import UMP.HIHint
import UMP.CertifiedBudget

/-!
# Checkpointed passes with no exhaustive fallback on the executed path
-/

namespace UMP.Reserve
open Layers Dictionary Cover
open Certified (Trace ask_spec)

variable {F : Type} [Field F] [DecidableEq F] {q r n : ℕ} {s : Selection n}
    {A : PairMatrix F r n}

def quickAsk (e : F ≃ Fin q) (A : PairMatrix F r n) (s : Selection n) :=
  Certified.branch e (Stored.unpack (prepare A s))

def sweep (e : F ≃ Fin q) (A : PairMatrix F r n) :
    ℕ → ℕ → Bool → Selection n → Trace n
  | 0,_,_,s => ⟨([],s),[]⟩
  | f+1,a,fresh,s =>
    if skip r a s then ⟨([],s),[]⟩
    else if fresh && quickAsk e A s != .resume then ⟨([],s),[s]⟩
    else
      let z := guided A a s
      let y := sweep e A f (a+1) (!z.1.isEmpty) z.2
      ⟨(z.1 ++ y.answer.1,y.answer.2), (if fresh then [s] else []) ++ y.requests⟩

omit [DecidableEq F] in
private theorem done {a : ℕ} (ho : Optimal A s) : Segment A s a ([],s) :=
  ⟨⟨ho.1,fun t gt => ((optimal_iff_no_gain ho.1).mp ho ⟨t,gt⟩).elim⟩,rfl,fun g => g⟩

theorem sweep_spec (e : F ≃ Fin q) (f a : ℕ) (fresh : Bool) (ha : 1 ≤ a)
    (hs : Ready A a s) :
    let y := sweep e A f a fresh s
    Segment A s (a+f) y.answer ∧ ∀ t ∈ y.requests, Independent A t := by
  induction f generalizing s a fresh with
  | zero => exact ⟨⟨hs,rfl,fun g => g⟩,by simp [sweep]⟩
  | succ f ih =>
    rw [sweep]
    split
    · next h => exact ⟨done (hs.optimal h),by simp⟩
    · split
      · next ok =>
        have ho := (ask_spec e hs.1).2 (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp ok).2)
        exact ⟨done ho,by simp [hs.1]⟩
      · have hz := guided_spec ha hs
        obtain ⟨hy,hv⟩ := ih (a+1) (!(guided A a s).1.isEmpty) (by omega) hz.ready
        rw [show a+f.succ = a+1+f by omega]
        refine ⟨⟨hy.ready,?_,?_⟩,?_⟩
        · dsimp only
          rw [hy.count,hz.count,List.length_append,add_assoc]
        · intro l u h
          dsimp only
          rw [List.append_assoc]
          exact hz.join (hy.join h)
        · intro t ht
          rcases List.mem_append.mp ht with h | h
          · cases fresh <;> simp at h
            exact h.symm ▸ hs.1
          · exact hv t h

theorem sweep_count (e : F ≃ Fin q) (A : PairMatrix F r n) (f a : ℕ)
    (fresh : Bool) (s : Selection n) :
    let t := sweep e A f a fresh s
    t.requests.length ≤ f ∧ t.requests.length ≤ fresh.toNat + t.answer.1.length := by
  induction f generalizing s a fresh with
  | zero => simp [sweep]
  | succ f ih =>
    rw [sweep]
    split
    · simp
    · split
      · next ok =>
        have hf := (Bool.and_eq_true _ _ |>.mp ok).1
        simp [hf]
      · let z := guided A a s
        have count := ih (a+1) (!z.1.isEmpty) z.2
        have hl : (!z.1.isEmpty).toNat ≤ z.1.length := by
          cases z.1 <;> simp
        dsimp only [z] at count hl
        cases fresh <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.length_append,
          List.length_cons,List.length_nil,Bool.toNat_false,Bool.toNat_true] <;> omega

end UMP.Reserve
