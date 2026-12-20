import UMP.UnitSplitPack

/-! # Lifting the answer with a single scalar tabulation -/
namespace UMP.UnitCost.Split
open Positions Dedup
variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ} (A : PairMatrix F r n)

def spread : Code F (Array ℕ × Array Bool) (Array Bool) :=
  let i : Code F ((Array ℕ × Array Bool) × ℕ) ℕ :=
    .pipe (.both (.both (.pipe .fst .fst) .snd) .pairs) .read
  .tab .pairs (.pipe (.both (.both (.pipe .fst .snd) i) (.bit false)) .read)

theorem spread_spec (a : Array ℕ) (z : Array Bool) :
    let t := spread.run A (a,z)
    t.1.size = n ∧ t.2 = 3+22*n ∧ ∀ i : Fin n,
      i ∈ selected n t.1 ↔ z[a[i.val]?.getD n]? = some true := by
  refine ⟨by simp [spread,Code.run,build],?_,?_⟩
  · simp [spread,Code.run,build,Finset.sum_const,smul_eq_mul]
    omega
  · intro i
    simp [selected,spread,Code.run,build]
    cases z[a[i.val]?.getD n]? <;> simp

variable {A} {b : Array Bool} {s : Positions.State}
    (v : Valid b n s) (h : Marks A b)

omit [Field F] [DecidableEq F] in
theorem inverse (j : Fin s.1) (x : Fin n) :
    s.2.2[x.val]?.getD n = j.val ↔ (compressed v h).rep j = x := by
  rw [v.rank _ x.isLt]
  by_cases m : b[x.val]?.getD false = true
  · obtain ⟨i,e,u⟩ := found v x m
    rw [ite_eq_left m,Option.getD_some,← u]
    exact ⟨fun w => (Fin.ext w : i = j) ▸ e,fun g =>
      congrArg Fin.val (at_injective v (e.trans g.symm))⟩
  · have impossible : n ≠ j.val := (j.isLt.trans_le (compressed v h).count_le).ne.symm
    have off : (compressed v h).rep j ≠ x := by
      intro eq
      exact m (eq ▸ (show b[((compressed v h).rep j).val]?.getD false = true from markedAt v j))
    rw [ite_eq_right m,Option.getD_some,h.size]
    exact iff_of_false impossible off

theorem lifted (z : Array Bool) (sz : z.size = s.1) :
    selected n (spread.run A (s.2.2,z)).1 = (compressed v h).lift (selected s.1 z) := by
  ext x
  rw [(spread_spec A s.2.2 z).2.2 x,Compression.lift,Finset.mem_map]
  constructor
  · intro t
    have lt : s.2.2[x.val]?.getD n < z.size := (Array.getElem?_eq_some_iff.mp t).choose
    let j : Fin s.1 := ⟨_,lt.trans_eq sz⟩
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,t⟩,(inverse v h j x).mp rfl⟩
  · rintro ⟨j,hj,e⟩
    rw [(inverse v h j x).mpr e]
    exact (Finset.mem_filter.mp hj).2

end UMP.UnitCost.Split
