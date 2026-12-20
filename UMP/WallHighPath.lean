import UMP.WallHighGraph

/-! # Joining the stored row path and the stored two-column continuation

A central pair is used once. Each higher step contributes two records.
The list is fixed before the test, including the order of the two
coefficients at every step.
-/
namespace UMP.Shell.Chain.Probe
open Matrix
variable {F E : Type} [Field F] [DecidableEq F] [AddCommGroup E] [Module F E]
    {m p h f b : ℕ} {M : Matrix (Position m) (Position m) F}
    {a : Position m → ℕ} {v : Position m → E} {x y u : Position m} {z : E}

def joinPath (M : Matrix (Position m) (Position m) F) (a : Position m → ℕ)
    (h p f : ℕ) (u x y : Position m) :=
  let b := 2*h+1-f
  backtrack (forward M a (indexed a) p (b-p)).history u ++ suffix M a h (h-b) x y

variable (L : Layout a swap (anchor _) (test _) h p f)
    (tight : Complementary (2*h+1) a M) (high : h < f)
    (mu : u ∈ rowsAt M a h p f) (edge : (x,y) ∈ linksAt M a h f)

include L tight high mu edge in
theorem joinPath_length : (joinPath M a h p f u x y).length = f-p := by
  let b := 2*h+1-f
  have cap := L.cap
  have small := L.ph
  have le : f ≤ 2*h+1 := by omega
  obtain ⟨gx,gy,tail⟩ := (links_iff tight high le).mp edge
  have sum : h-b+b = h := by dsimp [b];omega
  have g1 : a x+b = 2*h+1 := by dsimp [b];omega
  have g2 : a y+b = 2*h+1 := by dsimp [b];omega
  rw [joinPath,List.length_append,(last_length L mu).2,
    suffix_length L tight high _ b sum g1 g2 tail]
  dsimp only [b]
  omega

include L tight high mu edge in
theorem joinPath_in {l : ℕ} (q : Fin l → Fin m)
    (cover : ∀ i ∈ joinPath M a h p f u x y, ∃ j, q j = i) :
    Recovered (M.submatrix (choose q id) (choose q id)) (a ∘ choose q id)
      swap (anchor _) (test _) h p f (v ∘ choose q id) (direction M v u x y) := by
  let b := 2*h+1-f
  have cap := L.cap
  have small := L.ph
  have le : f ≤ 2*h+1 := by omega
  have pb : p ≤ b := by dsimp [b];omega
  obtain ⟨gx,gy,tail⟩ := (links_iff tight high le).mp edge
  obtain ⟨_,gu,nu⟩ := (rows_iff pb).mp mu
  have sum : h-b+b = h := by dsimp [b];omega
  have g1 : a x+b = 2*h+1 := by dsimp [b];omega
  have g2 : a y+b = 2*h+1 := by dsimp [b];omega
  obtain ⟨r,er,path⟩ := backtrack_in (indexed_mem a) _ (last_length L mu).1 q
    (fun i m => cover i (List.mem_append_left _ m))
  obtain ⟨i,j,ei,ej,more⟩ := suffix_in L tight high _ b sum g1 g2 tail q
    (fun i m => cover i (List.mem_append_right _ m))
  rw [Nat.add_sub_of_le pb] at path
  rw [Recovered,ite_eq_right (not_le.mpr high)]
  refine ⟨r,i,j,path,?_,?_,?_,?_,more,?_⟩
  · rw [Function.comp_apply,er,gu]
  · intro e
    subst r
    exact nu er.symm
  · rw [Function.comp_apply,ei,gx]
  · rw [Function.comp_apply,ej,gy]
  · simp only [direction,Function.comp_apply,submatrix_apply,er,ei,ej]

end UMP.Shell.Chain.Probe
