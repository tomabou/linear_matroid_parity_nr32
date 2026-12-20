import UMP.CoverLines
import UMP.CoverReduce
import UMP.ColorPermWalk

/-!
# Deciding existence of a tight linear cover

For any completed dictionary, this procedure finds a hitting subspace
of dimension at most the current cardinality whenever one exists.
The equivalence quantifies over *all* subspaces of the input row space.
Failure excludes only this type of upper bound.
-/

namespace UMP.Cover.Lines
open Dictionary Augment Module

variable {F : Type} [Field F] {q n r : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n}

def Tight (A : PairMatrix F r n) (s : Selection n) : Prop :=
  ∃ U : Submodule F (Fin r → F), finrank F U ≤ s.card ∧ ∀ j, Hits A U j

def palette (e : F ≃ Fin q) : List (Dir F) :=
  none :: (List.finRange q).map (fun i => some (e.symm i))

omit [Field F] in
theorem palette_full (e : F ≃ Fin q) (d : Dir F) : d ∈ palette e := by
  cases d with
  | none => exact List.mem_cons_self ..
  | some d => exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨e d,List.mem_finRange _,congrArg some (e.symm_apply_apply _)⟩)

variable [DecidableEq F]

def find (e : F ≃ Fin q) (M : Data F s Z) :=
  ColorPerm.Walk.solve (palette e) (positives M) (links M)

theorem find_spec (e : F ≃ Fin q) (M : Data F s Z) :
    match find e M with
    | some f => Valid M (leftDir f) (rightDir f)
    | none => ∀ v w, ¬ Valid M v w := by
  have h := ColorPerm.Walk.solve_spec (palette e) (palette_full e) (positives M) (links M)
  unfold find
  cases hq : ColorPerm.Walk.solve (palette e) (positives M) (links M) with
  | some f => rw [hq] at h; exact (decode_iff f M).mp h
  | none =>
    rw [hq] at h
    intro v w bad
    obtain ⟨f,hf⟩ := normalize bad
    exact h f ((decode_iff f M).mpr hf)

theorem found_iff (e : F ≃ Fin q) (h : Completed A s Z) :
    (find e (fundamental h)).isSome = true ↔ Tight A s := by
  rw [Tight,← exists_valid_iff h]
  have hs := find_spec e (fundamental h)
  cases he : find e (fundamental h) with
  | some f =>
    rw [he] at hs
    exact ⟨fun _ => ⟨_,_,hs⟩,fun _ => rfl⟩
  | none =>
    rw [he] at hs
    exact ⟨fun h => by contradiction,fun ⟨v,w,h⟩ => (hs v w h).elim⟩

theorem certificate (e : F ≃ Fin q) (h : Completed A s Z) {f : Vars s → Dir F}
    (ok : find e (fundamental h) = some f) :
    Optimal A s ∧ finrank F (lineSpan A (leftDir f)) = s.card ∧
    ∀ j, Hits A (lineSpan A (leftDir f)) j := by
  have hv := find_spec e (fundamental h)
  rw [ok] at hv
  have hv' : Valid (fundamental h) (leftDir f) (rightDir f) := hv
  exact ⟨optimal h hv',lineRank h.independent hv'.1,valid_hits h hv'⟩

theorem accepts (e : F ≃ Fin q) (h : Completed A s Z)
    (ok : (find e (fundamental h)).isSome = true) : Optimal A s := by
  obtain ⟨v,w,hv⟩ := (exists_valid_iff h).mpr ((found_iff e h).mp ok)
  exact optimal h hv

/-- The formula passed to implication search when all domains are nonempty. -/
def formula (e : F ≃ Fin q) (M : Data F s Z) :=
  ColorPerm.Walk.encode (palette e) (positives M) (links M)

theorem visits (M : Data F s Z) (hr : 2*s.card+Z.card = r) :
    (ColorPerm.Walk.build (links M)).2 ≤ 3 * (n*r) :=
  (ColorPerm.Walk.build_count _).trans (Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (size M hr)))

theorem formula_length (e : F ≃ Fin q) (M : Data F s Z) (hr : 2*s.card+Z.card = r) :
    (formula e M).length ≤ (1+2*(q+1))*(n*r) := by
  apply (ColorPerm.Walk.encode_length _ _ _).trans
  simp only [palette,List.length_cons,List.length_map,List.length_finRange]
  apply le_trans _ (Nat.mul_le_mul_left (1+2*(q+1)) (size M hr))
  rw [Nat.mul_add (1+2*(q+1))]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

/-- Both branches of every race count. This measures propagation,
excluding construction of the representatives and adjacency lookup. -/
theorem propagation (e : F ≃ Fin q) (h : Completed A s Z) :
    2 * (TwoSat.Parallel.run (formula e (fundamental h))).2 ≤
      12 * ((1+2*(q+1))*(n*r)) :=
  (TwoSat.Parallel.run_count _).trans (Nat.mul_le_mul_left _ (formula_length _ _ h.2))

end UMP.Cover.Lines
