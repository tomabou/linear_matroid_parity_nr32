import UMP.ShellBandProbePath

/-! # Joining the independent forward and backward witnesses

Each witness clears the kernel at a disjoint interval of grade pairs.
At the shared boundary one final probe minor suffices. No nonzero
determinant term or independence of the assembled support is assumed.
-/
namespace UMP.Shell.Chain.Probe
open Finset Matrix

variable {X F : Type*} [Field F] [Fintype X] [DecidableEq X]
    {h p f b : ℕ} {a : X → ℕ} {sw : X → X} {r t u x y : X} {M : Matrix X X F}
    (tight : Complementary (2*h+1) a M) (skew : ∀ i j, M i j = -M j i)
    (sh : Shape a h p f)

private def Clear (M : Matrix X X F) (a : X → ℕ) (h b : ℕ) :=
  ∀ z, M *ᵥ z = 0 → ∀ i, a i = b ∨ a i + b = 2*h+1 → z i = 0

include tight skew sh

omit [DecidableEq X] in
private theorem clear_one (pb : p ≤ b) (bh : b ≤ h) (bf : b ≤ f)
    (single : b < 2*h+1-f) (gr : a r = b) (hit : M r x ≠ 0) :
    Clear M a h b := by
  have cnt : (atGrade a b).card = 1 := by rw [sh.width b bh]; split_ifs <;> omega
  have gx : a x = 2*h+1-b := by have := tight _ _ hit; omega
  have flip : M x r ≠ 0 := fun e => hit (by rw [skew,e,neg_zero])
  intro z ker i side
  rcases side with lo|hi
  · exact single_zero tight ker gr cnt flip i lo
  · exact single_zero tight ker gx ((sh.opp b bh).trans cnt) hit i (by omega)

private theorem clear_two (pb : p ≤ b) (bh : b ≤ h) (bf : b ≤ f)
    (double : 2*h+1-f ≤ b) (gr : a r = b) (gt : a t = b)
    (nz : minor M r t x y ≠ 0) : Clear M a h b := by
  have cnt : (atGrade a b).card = 2 := by rw [sh.width b bh]; split_ifs <;> omega
  obtain ⟨_,gx,gy⟩ := minor_grades tight gr gt nz
  have flip : minor M x y r t ≠ 0 := by
    unfold minor
    rw [skew x r,skew y t,skew x t,skew y r,neg_mul_neg,neg_mul_neg,mul_comm (M t x)]
    exact nz
  intro z ker i side
  rcases side with lo|hi
  · exact double_zero tight ker gx gy gr gt cnt flip i lo
  · exact double_zero tight ker (by omega) (by omega) (by omega) (by omega)
      ((sh.opp b bh).trans cnt) nz i (by omega)

omit [DecidableEq X] in
private theorem clear_reach (path : Reach M a sw p r b u) (bh : b ≤ h)
    (bf : b ≤ f) (endAt : b ≤ 2*h+1-f) :
    ∀ m, p ≤ m → m < b → Clear M a h m := by
  induction path with
  | start => intros; omega
  | @step n v w _ gv _ nz ih =>
    intro m pm mn
    by_cases eq : m = n
    · subst m
      exact clear_one tight skew sh pm (by omega) (by omega) (by omega) gv nz
    · exact ih (by omega) (by omega) (by omega) m pm (by omega)

private theorem clear_tail (path : Tail M a sw h b x y)
    (high : h < f) (startAt : 2*h+1-f ≤ b) (pb : p ≤ b) :
    ∀ m, b < m → m ≤ h → Clear M a h m := by
  induction path with
  | middle => intros; omega
  | @step n x y u v nh gx gy nz _ ih =>
    intro m mn mh
    by_cases eq : m = n+1
    · subst m
      exact clear_two tight skew sh (by omega) nh (by omega) (by omega) gx gy nz
    · exact ih (by omega) (by omega) m (by omega) mh

omit skew tight in
private theorem clear_all (all : ∀ m, p ≤ m → m ≤ h → m ≤ f → Clear M a h m) :
    M.det ≠ 0 := by
  apply (UMP.Shell.Border.det_kernel _).mpr
  intro z ker
  funext i
  obtain ⟨m,pm,mh,mf,side⟩ := sh.covers i
  exact all m pm mh mf z ker i side

theorem reverse_low (low : f ≤ h) (proof : Low M a sw r t p f) : M.det ≠ 0 := by
  obtain ⟨u,path,gu,hit⟩ := proof
  apply clear_all sh
  intro m pm mh mf
  by_cases eq : m = f
  · subst m
    exact clear_one tight skew sh pm mh le_rfl (by omega) gu hit
  · exact clear_reach tight skew sh path low le_rfl (by omega) m pm (by omega)

theorem reverse_high (L : Layout a sw r t h p f)
    (high : h < f) (proof : High M a sw r t h p f) : M.det ≠ 0 := by
  obtain ⟨u,x,y,path,gu,nz,back⟩ := proof
  have cap := L.cap
  apply clear_all sh
  intro m pm mh mf
  rcases lt_trichotomy m (2*h+1-f) with lt|eq|gt
  · exact clear_reach tight skew sh path (by omega) (by omega) le_rfl m pm lt
  · subst m
    exact clear_two tight skew sh pm mh mf le_rfl gu L.probe nz
  · exact clear_tail tight skew sh back high le_rfl (by omega) m gt mh

end UMP.Shell.Chain.Probe
