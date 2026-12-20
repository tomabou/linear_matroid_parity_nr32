import UMP.PanelsRestore

/-!
# Executable restoration by single-column pivots

The set of incoming columns stays fixed. Reusing a column is impossible
because after insertion its coordinates are a unit vector in a row that
will never again be requested. The output records which input column
occupies each reassigned row. No determinant or basis is computed at run time.
-/

namespace UMP.Panels.Exec

open Module Matrix Augment Dictionary
variable {F I J V : Type} [Field F] [DecidableEq I]

def update (M : Matrix I J F) (i : I) (j : J) : Matrix I J F :=
  let a := (M i j)⁻¹
  Matrix.of fun k l => if k = i then a * M i l else M k l - M k j * a * M i l

abbrev Output (I J F : Type) := Matrix I J F × (I → Option J)

def run [DecidableEq F] (fresh : List J) : List I → Matrix I J F → Option (Output I J F)
  | [], M => some (M, fun _ => none)
  | i :: is, M =>
    match fresh.find? (fun j => M i j != 0) with
    | none => none
    | some j => (run fresh is (update M i j)).map (fun z =>
        (z.1, Function.update z.2 i (some j)))

variable [AddCommGroup V] [Module F V] [Fintype I]

theorem scalar (B : Basis I F V) (v : J → V) (i : I) (j : J)
    (h : coords B id v i j ≠ 0) :
    ∃ C : Basis I F V, C i = v j ∧ (∀ k, k ≠ i → C k = B k) ∧
      update (coords B id v) i j = coords C id v := by
  let u := Equiv.sumCompl (fun k => k = i)
  let w := fun _ : {k // k = i} => v j
  let U := coords B (u ∘ Sum.inl) w
  have hu : U.det ≠ 0 := by rw [Matrix.det_unique]; exact h
  obtain ⟨C,hn,ho,hup⟩ := one_panel B u w hu
  refine ⟨C,hn ⟨i,rfl⟩,fun k hk => ho ⟨k,hk⟩,?_⟩
  have hi : U⁻¹ default default = (coords B id v i j)⁻¹ := by
    rw [← Matrix.det_unique U⁻¹, Matrix.det_nonsing_inv, Matrix.det_unique]
    exact Ring.inverse_eq_inv _
  ext k l
  rw [update, Matrix.of_apply]
  split
  · next e =>
      subst k
      have hp := congrArg (fun M => M (.inl default) (.inr l)) (hup v)
      simp only [pivot, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply,
        Fintype.sum_unique] at hp
      rw [← hi]
      exact hp.symm
  · next e =>
      have hp := congrArg (fun M => M (.inr ⟨k,e⟩) (.inr l)) (hup v)
      simp only [pivot, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_unique] at hp
      rw [← hi]
      exact hp.symm

/-- The set of vectors to be present on completion. -/
def target (B : Basis I F V) (v : J → V) (rows : List I) (fresh : List J) :=
  B '' {i | i ∉ rows} ∪ v '' {j | j ∈ fresh}

omit [Fintype I] in
theorem target_step {B C : Basis I F V} {v : J → V} {i : I} {j : J}
    {rows : List I} {fresh : List J}
    (hj : j ∈ fresh) (hn : C i = v j) (ho : ∀ k, k ≠ i → C k = B k) :
    target C v rows fresh = target B v (i :: rows) fresh := by
  apply Set.Subset.antisymm
  · rintro _ (⟨k,hk,rfl⟩|h)
    · by_cases e : k = i
      · subst k; exact Or.inr ⟨j,hj,hn.symm⟩
      · exact Or.inl ⟨k,fun h => hk ((List.mem_cons.mp h).resolve_left e),(ho k e).symm⟩
    · exact Or.inr h
  · rintro _ (⟨k,hk,rfl⟩|h)
    · have e : k ≠ i := fun h => hk (List.mem_cons.mpr (Or.inl h))
      exact Or.inl ⟨k,fun h => hk (List.mem_cons_of_mem i h),ho k e⟩
    · exact Or.inr h

theorem nonzero {B : Basis I F V} {v : J → V} {i : I} {rows : List I}
    {fresh : List J}
    (ht : Submodule.span F (target B v (i :: rows) fresh) = ⊤) :
    ∃ j ∈ fresh, coords B id v i j ≠ 0 := by
  by_contra! he
  let f : V →ₗ[F] F := (LinearMap.proj i).comp B.equivFun.toLinearMap
  have hz : Submodule.span F (target B v (i :: rows) fresh) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ (⟨k,hk,rfl⟩|⟨j,hj,rfl⟩)
    · have hki : k ≠ i := fun e => hk (List.mem_cons.mpr (Or.inl e))
      exact LinearMap.mem_ker.mpr ((B.equivFun_self k i).trans (ite_eq_right hki))
    · exact LinearMap.mem_ker.mpr (he j hj)
  rw [ht] at hz
  have hi : B.equivFun (B i) i = 0 := LinearMap.mem_ker.mp (hz (Submodule.mem_top : B i ∈ ⊤))
  rw [B.equivFun_self, ite_eq_left rfl] at hi
  exact one_ne_zero hi

variable [DecidableEq F]

theorem run_spec (B : Basis I F V) (v : J → V) (rows : List I) (fresh : List J)
    (hd : rows.Nodup) (ht : Submodule.span F (target B v rows fresh) = ⊤) :
    ∃ (D : Basis I F V) (src : I → Option J),
      run fresh rows (coords B id v) = some (coords D id v, src) ∧
      (∀ k, k ∈ rows → ∃ j ∈ fresh, src k = some j ∧ D k = v j) ∧
      (∀ k, k ∉ rows → src k = none ∧ D k = B k) := by
  induction rows generalizing B with
  | nil => exact ⟨B,fun _ => none,rfl,by simp,fun _ _ => ⟨rfl,rfl⟩⟩
  | cons i is ih =>
    cases he : fresh.find? (fun j => coords B id v i j != 0) with
    | none =>
      obtain ⟨j,hj,hne⟩ := nonzero ht
      exact False.elim (hne (by simpa using List.find?_eq_none.mp he j hj))
    | some j =>
      have hj := List.mem_of_find?_eq_some he
      obtain ⟨C,hn,ho,hc⟩ := scalar B v i j (by simpa using List.find?_some he)
      obtain ⟨D,src,hr,ha,hb⟩ :=
        ih C (List.nodup_cons.mp hd).2 (by rw [target_step hj hn ho]; exact ht)
      refine ⟨D,Function.update src i (some j),?_,?_,?_⟩
      · simp only [run, he, hc, hr, Option.map_some]
      · intro k hk
        by_cases e : k = i
        · subst k
          exact ⟨j,hj,Function.update_self _ _ _,(hb i hd.notMem).2.trans hn⟩
        · rw [Function.update_of_ne e]
          exact ha k ((List.mem_cons.mp hk).resolve_left e)
      · intro k hk
        have e : k ≠ i := fun h => hk (List.mem_cons.mpr (Or.inl h))
        rw [Function.update_of_ne e]
        obtain ⟨hz,hh⟩ := hb k (fun h => hk (List.mem_cons_of_mem i h))
        exact ⟨hz,hh.trans (ho k e)⟩

end UMP.Panels.Exec
