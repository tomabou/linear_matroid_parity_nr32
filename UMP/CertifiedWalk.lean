import UMP.Certified

/-!
# Rechecking certificates only when the selected set might have changed

The record contains a trace of the calls for proof purposes. The first
walk uses at most one call per layer. The second uses at most one plus
the number of successful changes, even across long runs of empty layers.
-/

namespace UMP.Certified

open Layers Cover Dictionary

variable {F : Type} [Field F] [DecidableEq F] {q r n : ℕ} {s : Selection n}
    {A : PairMatrix F r n}

structure Trace (n : ℕ) where
  answer : List (Selection n) × Selection n
  requests : List (Selection n)

def ask (e : F ≃ Fin q) (A : PairMatrix F r n) (s : Selection n) :=
  branch e (Blocks.table A s)

theorem table_spec (hs : Independent A s) :
    ∃ h : Augment.Completed A s (Blocks.active A s), Blocks.table A s = fundamental h := by
  have h := Blocks.complete A s (of_decide_eq_true (rankTest_iff.mpr hs))
  exact ⟨h,Blocks.table_eq A s h⟩

theorem ask_spec (e : F ≃ Fin q) (hs : Independent A s) :
    (ask e A s ≠ .resume ↔ Lines.Tight A s ∨ Splits (Blocks.table A s)) ∧
    (ask e A s ≠ .resume → Optimal A s) := by
  obtain ⟨h,he⟩ := table_spec hs
  rw [ask,he]
  exact branch_spec e h

def sweep (e : F ≃ Fin q) (A : PairMatrix F r n) :
    ℕ → ℕ → Bool → Selection n → Trace n
  | 0,_,_,s => ⟨([],s),[]⟩
  | f+1,a,fresh,s =>
    if skip r a s then ⟨([],s),[]⟩
    else if fresh && ask e A s != .resume then ⟨([],s),[s]⟩
    else
      let z := pass r (seek A) a s
      let y := sweep e A f (a+1) (!z.1.isEmpty) z.2
      ⟨(z.1 ++ y.answer.1,y.answer.2), (if fresh then [s] else []) ++ y.requests⟩

theorem sweep_eq (e : F ≃ Fin q) (f a : ℕ) (fresh : Bool) (hs : Ready A a s) :
    (sweep e A f a fresh s).answer = walk r (seek A) f a s ∧
      ∀ t ∈ (sweep e A f a fresh s).requests, Independent A t := by
  induction f generalizing s a fresh with
  | zero => simp [sweep,walk]
  | succ f ih =>
    rw [sweep,walk]
    split
    · simp
    · split
      · next ok =>
        have ha := (ask_spec e hs.1).2 (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp ok).2)
        simp only [unchanged ha,Guarded.walk_optimal ha,List.nil_append]
        simp [hs.1]
      · have hh := (pass_spec (seek_exact A) hs).1.ready
        obtain ⟨he,hy⟩ := ih (a+1) (!(pass r (seek A) a s).1.isEmpty) hh
        dsimp only
        rw [he]
        refine ⟨rfl,?_⟩
        intro t ht
        rcases List.mem_append.mp ht with h | h
        · cases fresh <;> simp at h
          exact h.symm ▸ hs.1
        · exact hy t h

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
      · let z := pass r (seek A) a s
        have count := ih (a+1) (!z.1.isEmpty) z.2
        have hl : (!z.1.isEmpty).toNat ≤ z.1.length := by
          cases z.1 <;> simp
        dsimp only [z] at count hl
        cases fresh <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.length_append,
          List.length_cons,List.length_nil,Bool.toNat_false,Bool.toNat_true] <;> omega

end UMP.Certified
