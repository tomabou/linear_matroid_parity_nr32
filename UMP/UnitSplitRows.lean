import UMP.UnitSplitList

/-!
# A scalar fold over the rows of both columns

The final names characterize equality of the complete ordered pair.
The loop never stores a packed word or uses it as a key.
-/
namespace UMP.UnitCost.Split
variable {F : Type} [Field F] [DecidableEq F] {n r m q : ℕ}
    (A : PairMatrix F r n) (L : UnitAlphabet.Letters F q)
open Dedup

def same (m : ℕ) (x y : Fin n) : Prop :=
  ∀ i : Fin r, i.val < m → ∀ b, A i (x,b) = A i (y,b)

omit [Field F] [DecidableEq F] in
theorem same_next (i : Fin r) (x y : Fin n) :
    same A (i.val+1) x y ↔ same A i.val x y ∧ ∀ b, A i (x,b) = A i (y,b) := by
  refine ⟨fun h => ⟨fun j le => h j (Nat.lt_succ_of_lt le),h i (Nat.lt_succ_self _)⟩,?_⟩
  intro h j lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h'|h'
  · exact h.1 j h'
  · exact (Fin.ext h' : j = i).symm ▸ h.2

omit [Field F] [DecidableEq F] in
theorem same_end (x y : Fin n) : same A r x y ↔ word A x = word A y := by
  exact ⟨fun h => funext fun z => h z.1 z.1.isLt z.2,
    fun e i _ b => congrFun e (i,b)⟩

def oneRow : Code F ((Unit × ℕ) × Names) Names :=
  .pipe (.both (.pipe .fst .snd) .snd) (cascade (letters L))

def grouping : Code F Unit Names :=
  .fold .rows (.tab .pairs .zero) (oneRow L)

def after (m : ℕ) :=
  iterate (fun i a => (oneRow L).run A (((),i),a)) (List.range m) (Positions.blank n)

def perRow (q n : ℕ) := 9 + (23 + 150*n)*(2*q)

omit [Field F] [DecidableEq F] in
theorem initial : NamesFor (Positions.blank n) (same A 0) := by
  refine ⟨by simp [Positions.blank],?_,?_⟩
  · intro x
    let j : Fin n := ⟨0,Nat.zero_lt_of_lt x.isLt⟩
    refine ⟨j,?_⟩
    simp [get,Positions.blank,x.isLt,j,Nat.zero_lt_of_lt x.isLt]
  · intro x y
    simp [get,Positions.blank,x.isLt,y.isLt,same]

theorem after_spec (m : ℕ) (le : m ≤ r) :
    NamesFor (after A L m).1 (same A m) ∧ (after A L m).2 ≤ 1 + perRow q n * m := by
  induction m with
  | zero => exact ⟨initial A,by simp [after,iterate]⟩
  | succ m ih =>
    let i : Fin r := ⟨m,le⟩
    obtain ⟨ok,cost⟩ := ih (by omega)
    obtain ⟨next,fee⟩ := cascade_spec A m ok (letters L)
    rw [length] at fee
    have e : after A L (m+1) =
        let z := (cascade (letters L)).run A (m,(after A L m).1)
        (z.1,(after A L m).2+(5+z.2+1+2)) := by
      unfold after
      rw [List.range_succ,iterate_last]
      rfl
    rw [e]
    refine ⟨next.change ?_,?_⟩
    · intro x y
      exact (and_congr_right fun _ => flags A L i x y).trans (same_next A i x y).symm
    · dsimp only
      rw [Nat.mul_succ (perRow q n)]
      unfold perRow at *
      omega

theorem grouping_spec :
    let z := (grouping L).run A ()
    NamesFor z.1 (fun x y => word A x = word A y) ∧
    z.2 ≤ 6+4*n+perRow q n*r := by
  obtain ⟨ok,cost⟩ := after_spec A L r le_rfl
  simp only [grouping,Code.run,build,Finset.sum_const,Finset.card_range,smul_eq_mul]
  refine ⟨ok.change (same_end A),?_⟩
  change 1+(1+(2+n*(1+3)))+1+(after A L r).2 ≤ _
  omega

end UMP.UnitCost.Split
