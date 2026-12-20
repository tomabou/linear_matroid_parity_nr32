import UMP.WallBandsSweep
import UMP.HIWallTest

/-! # Detection on thinned physical edges, before projection

The coefficient of a reached row may be nonzero even when its image
is invisible. The incident physical directions are combined using the
actual coefficients and a common reachable row, not merely their marks.
-/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeBasis Beta

variable {F E : Type} [Field F] [DecidableEq F] [AddCommGroup E] [Module F E] {m : ℕ}
    {M : Matrix (Position m) (Position m) F} {a : Position m → ℕ} {h p f : ℕ}
    {x y u : Position m}

theorem solve_sub (L : Layout a swap (anchor _) (test _) h p f)
    (tight : Complementary (2*h+1) a M) (high : h < f)
    (edge : (x,y) ∈ solve M a h p f) : (x,y) ∈ linksAt M a h f := by
  have e := (solve_spec L tight high).sub x y (.inl edge)
  have cap := L.cap.trans (Nat.sub_le _ _)
  rw [edges_eq tight high cap] at e
  exact (links_iff tight high cap).mpr e

theorem detect (L : Layout a swap (anchor _) (test _) h p f)
    (tight : Complementary (2*h+1) a M) (high : h < f)
    {v : Position m → E} {β : E →ₗ[F] F}
    (mu : u ∈ rowsAt M a h p f) (edge : (x,y) ∈ linksAt M a h f)
    (pass : β (direction M v u x y) ≠ 0) :
    ∃ r ∈ rowsAt M a h p f, ∃ i j, (i,j) ∈ solve M a h p f ∧
      β (direction M v r i j) ≠ 0 := by
  let us := rowsAt M a h p f
  let c (w : Position m) (r : Fin us.length) := M (us.get r) w
  let small := tree (solve M a h p f)
  let full := tree (linksAt M a h f)
  have live (i : Position m) : Live (marks M a h p f) i ↔ Live c i := by
    rw [live_iff]
    constructor
    · rintro ⟨z,mz,nz⟩
      obtain ⟨r,rfl⟩ := List.mem_iff_get.mp mz
      exact ⟨r,nz⟩
    · rintro ⟨r,nz⟩
      exact ⟨us.get r,us.get_mem r,nz⟩
  have thin := solve_spec L tight high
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

end UMP.Shell.Chain.Probe.Sweep
