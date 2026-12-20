import UMP.WallBandsNext
import UMP.WallHighPath

/-! # Recover a path using only the edges of the thinned sweep

At a successor grade the chosen predecessor need not be the one in an
unthinned enumeration. Its physical two-column minor and its own
continuation suffice. All selected offsets are fixed before applying a
test functional. -/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeBasis Matrix
variable {F E : Type} [Field F] [DecidableEq F] [AddCommGroup E] [Module F E]
    {m : ℕ} {M : Matrix (Position m) (Position m) F}
    {a : Position m → ℕ} {h p f : ℕ} {v : Position m → E} {x y u : Position m}

section
variable (M a h p)

def recoverTail : ℕ → Position m → Position m → List (Fin m)
  | 0,x,_ => slot x
  | n+1,x,y =>
    let q := previous M a h p n x y
    slot x ++ slot y ++ recoverTail n q.1 q.2

def compactJoin (f : ℕ) (u x y : Position m) :=
  let b := 2*h+1-f
  backtrack (forward M a (indexed a) p (b-p)).history u ++
    recoverTail M a h p (f-(h+1)) x y

end

variable (L : Layout a swap (anchor _) (test _) h p f)
    (tight : Complementary (2*h+1) a M) (high : h < f)

include L tight high in
theorem recoverTail_spec (n : ℕ) (cap : h+1+n ≤ f) (mem : tree (pass M a h p n) x y) :
    let xs := recoverTail M a h p n x y
    xs.length = 2*n+1 ∧
    ∀ {l : ℕ} (q : Fin l → Fin m), (∀ i ∈ xs, ∃ j, q j = i) →
      ∃ u v, choose q id u = x ∧ choose q id v = y ∧
        Tail (M.submatrix (choose q id) (choose q id)) (a ∘ choose q id) swap h (h-n) u v := by
  have room := L.cap
  have lo := L.ph
  have one {w} (u : h < a w) : (slot w).length = 1 := by
    rcases w with i|i|(_|_)
    · rfl
    · rfl
    · change h < a (anchor _) at u
      rw [L.anchor] at u
      omega
    · change h < a (test _) at u
      rw [L.probe] at u
      omega
  induction n generalizing x y with
  | zero =>
    obtain ⟨gx,_,tail⟩ := (pass_spec L tight 0 cap).sub x y mem
    rw [show 2*h+1-(h+1+0) = h by omega] at tail
    refine ⟨one (w := x) (by omega),?_⟩
    intro l q cover
    obtain ⟨u,e⟩ := slot_lift (x := x) q cover
    have middle : swap x = y := by
      cases tail with
      | middle eq => exact eq
      | step => omega
    exact ⟨u,swap u,e,by rw [choose_swap,e,middle],.middle rfl⟩
  | succ n ih =>
    obtain ⟨gx,gy,tail⟩ := (pass_spec L tight (n+1) cap).sub x y mem
    have heights : a (swap x) = h-(n+1)+1 ∧ a (swap y) = h-(n+1)+1 := by
      generalize b : 2*h+1-(h+1+(n+1)) = d at tail
      cases tail with
      | middle => omega
      | step => omega
    obtain ⟨prev,nz⟩ := previous_spec L tight n cap mem
    obtain ⟨len,back⟩ := ih (by omega) prev
    dsimp only [recoverTail]
    refine ⟨?_,?_⟩
    · rw [List.length_append,List.length_append,one (w := x) (by omega),
        one (w := y) (by omega),len]
      omega
    intro l q cover
    obtain ⟨u,eu⟩ := slot_lift (x := x) q (fun i m => cover i
      (List.mem_append_left _ (List.mem_append_left _ m)))
    obtain ⟨v,ev⟩ := slot_lift (x := y) q (fun i m => cover i
      (List.mem_append_left _ (List.mem_append_right _ m)))
    obtain ⟨s,t,es,et,trace⟩ := back q (fun i m => cover i (List.mem_append_right _ m))
    rw [show h-n = h-(n+1)+1 by omega] at trace
    refine ⟨u,v,eu,ev,.step (by omega) ?_ ?_ ?_ trace⟩
    · rw [Function.comp_apply,choose_swap,eu,heights.1]
    · rw [Function.comp_apply,choose_swap,ev,heights.2]
    · simp only [minor,Matrix.submatrix_apply,choose_swap,eu,ev,es,et]
      exact nz

variable (mu : u ∈ rowsAt M a h p f) (edge : (x,y) ∈ solve M a h p f)
include L tight high mu edge

theorem compactJoin_length : (compactJoin M a h p f u x y).length = f-p := by
  have cap := L.cap
  have small := L.ph
  have len := (recoverTail_spec L tight high (f-(h+1)) (by omega) (x := x) (y := y)
    (.inl edge)).1
  rw [compactJoin,List.length_append,(last_length L mu).2,len]
  omega

theorem compactJoin_in {l : ℕ} (q : Fin l → Fin m)
    (cover : ∀ i ∈ compactJoin M a h p f u x y, ∃ j, q j = i) :
    Recovered (M.submatrix (choose q id) (choose q id)) (a ∘ choose q id)
      swap (anchor _) (test _) h p f (v ∘ choose q id) (direction M v u x y) := by
  have cap := L.cap
  have small := L.ph
  have pb : p ≤ 2*h+1-f := by omega
  have mem : tree (pass M a h p (f-(h+1))) x y := .inl edge
  obtain ⟨gx,gy,_⟩ := (pass_spec L tight _ (by omega) |>.sub x y mem)
  obtain ⟨_,gu,nu⟩ := (rows_iff pb).mp mu
  obtain ⟨r,er,path⟩ := backtrack_in (indexed_mem a) _ (last_length L mu).1 q
    (fun i m => cover i (List.mem_append_left _ m))
  obtain ⟨i,j,ei,ej,more⟩ := (recoverTail_spec L tight high _ (by omega) mem).2 q
    (fun i m => cover i (List.mem_append_right _ m))
  rw [Nat.add_sub_of_le pb] at path
  rw [show h-(f-(h+1)) = 2*h+1-f by omega] at more
  rw [Recovered,ite_eq_right (not_le.mpr high)]
  refine ⟨r,i,j,path,?_,?_,?_,?_,more,?_⟩
  · rw [Function.comp_apply,er,gu]
  · intro e
    subst r
    exact nu er.symm
  · rw [Function.comp_apply,ei,gx]
    omega
  · rw [Function.comp_apply,ej,gy]
    omega
  · simp only [direction,Function.comp_apply,submatrix_apply,er,ei,ej]

end UMP.Shell.Chain.Probe.Sweep
