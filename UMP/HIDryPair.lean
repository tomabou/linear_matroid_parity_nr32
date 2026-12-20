import UMP.HIDryBalance

/-! # Every allocated pair occurs together on each labeled path -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

open Frozen Model
theorem hit_dummy_path (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) {z} (lab : t.labeled z = true)
    {e} (m : e ∈ t.dummy) : e.1 ≠ e.2 ∧ (e.1 ∈ t.path z ↔ e.2 ∈ t.path z) := by
  let E := embed n r (N+1)
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  let g := names E ps
  have hg : Function.Injective g := log.chain.separate.names embed_injective
  have pair {q} (hq : q ∈ t.dummy) : ∃ i, send g (dummyPair i) = q := by
    rw [log.stored,mem_pairs] at hq
    obtain ⟨p,hp,rfl⟩ := hq
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨i,named_pair E ps i⟩
  obtain ⟨i,rfl⟩ := pair m
  let w := fun v =>
    (if v = g (extra (i,false)) then (1:ℤ) else 0) - (if v = g (extra (i,true)) then 1 else 0)
  have cancel : t.Cancels w := by
    intro q hq
    obtain ⟨l,rfl⟩ := pair hq
    by_cases diff : l = i <;> simp [send,dummyPair,w,hg.eq_iff,extra,diff]
  have zer (v : Origin n r) : w (E v) = 0 := by
    have ne (b : Bool) : E v ≠ g (extra (i,b)) :=
      fun eq => log.not_original v ((onDummy_iff E log.stored _).mpr ⟨i,b,eq.symm⟩)
    simp [w,ne]
  have ctx := (hit_data hs bound hit).1
  obtain ⟨_,tr⟩ := ctx.1.2.2.2
  have real : ∀ a, (setup s (Blocks.active A s) N).real a = true → w a = 0 := by
    rintro (p|q) l
    · exact zer (.inl p)
    · cases l
  have root : ∀ a ∈ (setup s (Blocks.active A s) N).roots, w a = 0 := by
    intro a h
    simp only [setup,List.mem_map] at h
    obtain ⟨j,_,rfl⟩ := h
    exact zer (.inr j)
  have eq := aux_trace (setup_bank bound) real root tr cancel z lab
  rw [← List.sum_toFinset _ (ctx.2.2.1.simple z lab)] at eq
  simp only [price,ite_self,w,sum_sub_distrib,sum_ite_eq',List.mem_toFinset] at eq
  refine ⟨by simp [send,dummyPair,hg.eq_iff,extra],?_⟩
  change g (extra (i,false)) ∈ t.path z ↔ g (extra (i,true)) ∈ t.path z
  split_ifs at eq <;> simp_all

theorem dirty_pair (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (bad : ¬Independent A (project s t x y)) :
    ∃ e ∈ t.dummy, e.1 ≠ e.2 ∧
      (e.1 ∈ t.path x ∧ e.2 ∈ t.path x ∨ e.1 ∈ t.path y ∧ e.2 ∈ t.path y) := by
  obtain ⟨_,lx,ly,_⟩ := hit_data hs bound hit
  have aux : ¬∀ z ∈ t.path x ++ t.path y, ¬ OnDummy t z :=
    fun no => bad (clean_completed hs bound hit no).independent
  push Not at aux
  obtain ⟨z,m,e,mem,b⟩ := aux
  obtain ⟨ne,px⟩ := hit_dummy_path hs bound hit lx mem
  have py := (hit_dummy_path hs bound hit ly mem).2
  refine ⟨e,mem,ne,?_⟩
  rw [List.mem_append] at m
  rcases b with rfl|rfl <;> tauto

end UMP.HI.Reverse
