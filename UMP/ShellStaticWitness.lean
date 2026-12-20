import UMP.ShellOrder

/-!
# Two-entrance conservation for a retained inner edge

The inner block contains the exits of the two outside gates but not their
buds. Add two artificial zero entrances only in the proof. All folded
statistics, not just the ordinary size, can then use root_stat_all.
-/

namespace UMP.Shell.Fold
variable {D : ℕ} {A : Type*}

def Gate.reset (e : Gate D A) : Gate D A :=
  {e with t := 0, step := Nat.zero_lt_of_lt e.step}

theorem Matched.reset {e g : Gate D A} {s : List (Gate D A)}
    (h : Matched [e.u,g.u] [] s) :
    Matched [0,0] [] (e.reset :: g.reset :: s) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨⟨0,by omega⟩ :: ⟨0,by omega⟩ :: m, ?_⟩
  have hm' : (e.u :: g.u :: s.flatMap Gate.ends).Perm (links D m) := hm
  change (0 :: 0 :: D :: e.u :: D :: g.u :: s.flatMap Gate.ends).Perm
    (0 :: D :: 0 :: D :: links D m)
  exact ((List.Perm.swap D 0 _).trans
    (((List.Perm.swap D e.u _).trans (hm'.cons D)).cons 0 |>.cons D)).cons 0

theorem Matched.inner_stat {e g : Gate D A} {s : List (Gate D A)}
    (h : Matched [e.u,g.u] [] s) (a : ℕ → ℕ) (k : ℕ)
    (ha : ∀ i ≤ D, a i + a (D-i) = k) (mono : Monotone a) :
    a e.t + a g.t + ((e :: g :: s).map (Gate.gain a)).sum = k := by
  have eq := root_stat_all (Matched.reset (e := e) (g := g) h) a k ha mono
  simp only [List.map_cons,List.sum_cons,Gate.gain,Gate.reset] at eq ⊢
  have he := mono e.step.le
  have hg := mono g.step.le
  have he' := mono (Nat.zero_le e.t)
  have hg' := mono (Nat.zero_le g.t)
  omega

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]

/-- Derive the required pairing from a nonzero signed square determinant. -/
theorem inner_matched {e g : Gate D A} {s : List (Gate D A)}
    (M : Matrix I I F) (hm : M.det ≠ 0)
    (rows : List I) (nd : rows.Nodup) (full : ∀ i, i ∈ rows)
    (row col : I → ℕ)
    (levels : (e.u :: g.u :: s.flatMap Gate.ends).Perm (rows.map col ++ rows.map row))
    (tight : ∀ i j, M i j ≠ 0 → col j + row i = D) :
    Matched [e.u,g.u] [] s := by
  rw [Matrix.det_apply'] at hm
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have p : rows.Perm (rows.map σ) := by
    apply (List.perm_ext_iff_of_nodup nd (nd.map σ.injective)).mpr
    exact fun i => ⟨fun _ => List.mem_map.mpr ⟨σ.symm i,full _,σ.apply_symm_apply i⟩,
      fun _ => full i⟩
  have pair (i : I) := tight _ _ ((Finset.prod_ne_zero_iff.mp
    (right_ne_zero_of_mul hs)) i (Finset.mem_univ i))
  let m (i : I) : Fin (D+1) := ⟨col i,by have := pair i; omega⟩
  have paired (l : List I) : (l.map col ++ l.map (row ∘ σ)).Perm (links D (l.map m)) := by
    induction l with
    | nil => exact .nil
    | cons i t ih =>
      change (col i :: (t.map col ++ row (σ i) :: t.map (row ∘ σ))).Perm
        (col i :: (D-col i) :: links D (t.map m))
      rw [show D-col i = row (σ i) by have := pair i; omega]
      exact (List.perm_middle.trans (ih.cons _)).cons _
  have eq := levels.trans ((p.map row).append_left _)
  rw [List.map_map] at eq
  exact ⟨rows.map m,eq.trans (paired rows)⟩

variable {B : Type*} {e g : Gate D A} {s : List (Gate D A)}

/-- Each gate is realised by a list of real pair IDs, including both
outer gates. IDs need not be disjoint for the length bound. -/
theorem Matched.inner_length (h : Matched [e.u,g.u] [] s)
    (ids : Gate D A → List B)
    (width : ∀ i ∈ e :: g :: s, (ids i).length = i.u - i.t) :
    e.t + g.t + ((e :: g :: s).flatMap ids).length = D := by
  have hs := Matched.inner_stat (e := e) (g := g) h id D
    (fun i hi => by simp only [id_eq]; omega) monotone_id
  rw [List.length_flatMap]
  have eq : (e :: g :: s).map (fun a => (ids a).length) =
      (e :: g :: s).map (Gate.gain id) := List.map_congr_left width
  rw [eq]
  exact hs

theorem Matched.inner_card [DecidableEq B] (h : Matched [e.u,g.u] [] s)
    (ids : Gate D A → List B)
    (width : ∀ i ∈ e :: g :: s, (ids i).length = i.u - i.t)
    (disjoint : ((e :: g :: s).flatMap ids).Nodup) :
    ((e :: g :: s).flatMap ids).toFinset.card = D - e.t - g.t := by
  rw [List.toFinset_card_of_nodup disjoint]
  have := Matched.inner_length (e := e) (g := g) h ids width
  omega

end UMP.Shell.Fold
