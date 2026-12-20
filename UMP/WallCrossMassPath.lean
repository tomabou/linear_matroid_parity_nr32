import UMP.WallCrossMass

/-! # Transport a retained physical path through a change of transfer rule

Only the selected page and its stored predecessor are followed.  Submatrix
restriction transports the very same path, without repeating the search. -/
namespace UMP.Shell.Chain.Probe.Sweep.Adapt
open TreeBasis Matrix Beta
variable {F E : Type} [Field F] [DecidableEq F] [AddCommGroup E] [Module F E]
    {m : ℕ} {M : Matrix (Position m) (Position m) F}
    {a : Position m → ℕ} {h p f : ℕ} {v : Position m → E} {x y u : Position m}

section
variable (M a h p) (step : Next m)

def trace (n : ℕ) (x y : Position m) :=
  follow n (page a h step n) x y

theorem trace_succ (n : ℕ) (x y : Position m) :
    trace a h step (n+1) x y = slot x ++ slot y ++
      trace a h step n (priorPair a h step n x y).1 (priorPair a h step n x y).2 := by
  rfl

def compactJoin (f : ℕ) (u x y : Position m) :=
  let b := 2*h+1-f
  backtrack (forward M a (indexed a) p (b-p)).history u ++
    trace a h step (f-(h+1)) x y

end

variable {step : Next m} (run : ValidSteps M a h p f step) (L : Layout a swap (anchor _) (test _) h p f)
    (high : h < f)

include run L high in
theorem trace_spec (n : ℕ) (cap : h+1+n ≤ f) (mem : tree (links a h step n) x y) :
    let xs := trace a h step n x y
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
    obtain ⟨gx,_,tail⟩ := (links_spec run 0 cap).sub x y mem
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
    obtain ⟨gx,gy,tail⟩ := (links_spec run (n+1) cap).sub x y mem
    have heights : a (swap x) = h-(n+1)+1 ∧ a (swap y) = h-(n+1)+1 := by
      generalize b : 2*h+1-(h+1+(n+1)) = d at tail
      cases tail with
      | middle => omega
      | step => omega
    obtain ⟨prev,nz⟩ := prior_spec run n cap mem
    obtain ⟨len,back⟩ := ih (by omega) prev
    rw [trace_succ]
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

variable (mu : u ∈ rowsAt M a h p f) (edge : (x,y) ∈ result a h step f)
include run in
theorem solve_sub (L : Layout a swap (anchor _) (test _) h p f)
    (tight : Complementary (2*h+1) a M) (high : h < f)
    (edge : (x,y) ∈ result a h step f) : (x,y) ∈ linksAt M a h f := by
  have e := (result_spec run L tight high).sub x y (.inl edge)
  have cap := L.cap.trans (Nat.sub_le _ _)
  rw [edges_eq tight high cap] at e
  exact (links_iff tight high cap).mpr e

include run in
theorem detect (L : Layout a swap (anchor _) (test _) h p f)
    (tight : Complementary (2*h+1) a M) (high : h < f)
    {v : Position m → E} {β : E →ₗ[F] F}
    (mu : u ∈ rowsAt M a h p f) (edge : (x,y) ∈ linksAt M a h f)
    (pass : β (direction M v u x y) ≠ 0) :
    ∃ r ∈ rowsAt M a h p f, ∃ i j, (i,j) ∈ result a h step f ∧
      β (direction M v r i j) ≠ 0 := by
  let us := rowsAt M a h p f
  let c (w : Position m) (r : Fin us.length) := M (us.get r) w
  let small := tree (result a h step f)
  let full := tree (linksAt M a h f)
  have live (i : Position m) : Live (marks M a h p f) i ↔ Live c i := by
    rw [live_iff]
    constructor
    · rintro ⟨z,mz,nz⟩
      obtain ⟨r,rfl⟩ := List.mem_iff_get.mp mz
      exact ⟨r,nz⟩
    · rintro ⟨r,nz⟩
      exact ⟨us.get r,us.get_mem r,nz⟩
  have thin := result_spec run L tight high
  have kept : Preserves c small full := by
    refine ⟨thin.sub,?_,?_⟩
    · intro b k i j e li lj
      exact thin.connected b (fun r s l lr ls => k _ _ l ((live _).mp lr) ((live _).mp ls))
        i j e ((live _).mpr li) ((live _).mpr lj)
    · rintro i dead ⟨j,e,lj⟩
      obtain ⟨r,mr,lr⟩ := thin.marked i (mt (live _).mp dead) ⟨j,e,(live _).mpr lj⟩
      exact ⟨r,mr,(live _).mp lr⟩
  have inside : direction M v u x y ∈ space small c v := by
    rw [kept.span (fun _ _ e => Or.symm e) (fun _ _ e => Or.symm e)]
    obtain ⟨r,rfl⟩ := List.mem_iff_get.mp mu
    exact Submodule.subset_span ⟨⟨x,y,r⟩,.inl edge,rfl⟩
  obtain ⟨_,⟨d,e,rfl⟩,nz⟩ := Shell.span_iff_detect.mp inside β pass
  refine ⟨us.get d.row,us.get_mem d.row,?_⟩
  rcases e with direct|back
  · exact ⟨d.src,d.dst,direct,nz⟩
  · refine ⟨d.dst,d.src,back,?_⟩
    rw [show direction M v (us.get d.row) d.dst d.src = -ray c v d from by
      rw [ray,neg_sub]
      rfl,map_neg]
    exact neg_ne_zero.mpr nz


include run L high mu edge


theorem compactJoin_length : (compactJoin M a h p step f u x y).length = f-p := by
  have cap := L.cap
  have small := L.ph
  have len := (trace_spec run L high (f-(h+1)) (by omega) (x := x) (y := y)
    (.inl edge)).1
  rw [compactJoin,List.length_append,(last_length L mu).2,len]
  omega

theorem compactJoin_in {l : ℕ} (q : Fin l → Fin m)
    (cover : ∀ i ∈ compactJoin M a h p step f u x y, ∃ j, q j = i) :
    Recovered (M.submatrix (choose q id) (choose q id)) (a ∘ choose q id)
      swap (anchor _) (test _) h p f (v ∘ choose q id) (direction M v u x y) := by
  have cap := L.cap
  have small := L.ph
  have pb : p ≤ 2*h+1-f := by omega
  have mem : tree (links a h step (f-(h+1))) x y := .inl edge
  obtain ⟨gx,gy,_⟩ := (links_spec run _ (by omega) |>.sub x y mem)
  obtain ⟨_,gu,nu⟩ := (rows_iff pb).mp mu
  obtain ⟨r,er,path⟩ := backtrack_in (indexed_mem a) _ (last_length L mu).1 q
    (fun i m => cover i (List.mem_append_left _ m))
  obtain ⟨i,j,ei,ej,more⟩ := (trace_spec run L high _ (by omega) mem).2 q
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

end UMP.Shell.Chain.Probe.Sweep.Adapt
