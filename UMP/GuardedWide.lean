import UMP.Guarded
import UMP.Obstruction

/-!
# The old exponential family is accepted by the first guard check

This argument works for every maximal independent starting set. There
is no dependence on the pivot tie-breaking order.
-/

namespace UMP.WideExample
open Dictionary Finset Cover Cover.Binary

variable {F : Type} [Field F] {q : ℕ}
section
variable {k : ℕ} {hk : 0 < k} {s : Selection (3*k)}

theorem zero_guard (hs : Independent (input F k hk) s)
    (hb : Three.Blocked (input F k hk) s) :
    Certifies (input F k hk) s (zeros (3*k)) := by
  have all : s.image (group hk) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,Fintype.card_fin,card_image_of_injOn (independent_iff.mp hs),
      (blocked hs hb).2]
  intro j
  obtain ⟨i,hi,eq⟩ := mem_image.mp (show group hk j ∈ s.image (group hk) by rw [all]; simp)
  refine ⟨1,0,Or.inl one_ne_zero,?_⟩
  rw [one_smul,zero_smul,add_zero]
  apply Submodule.subset_span
  refine ⟨⟨i,hi⟩,?_⟩
  have ep : position hk (i,false) = position hk (j,false) := Fin.ext (congrArg (@Fin.val k) eq)
  funext x
  simp [input,zeros,ep]

end

variable [DecidableEq F]

theorem first_exit (e : F ≃ Fin q) (k : ℕ) (hk : 0 < k) :
    let A := input F k hk
    let x := Stored.firstPhase A
    Cover.check (Stored.unpack (Guarded.packAt A x.chosen x.active)) (zeros (3*k)) = true ∧
    Guarded.certify e A = some (zeros (3*k)) ∧
    Guarded.run e A = (x.path,x.chosen) ∧ Optimal A x.chosen ∧ x.chosen.card = k := by
  intro A x
  obtain ⟨p,b,h,he⟩ := Guarded.initial_spec A
  have ok := zero_guard p.feasible b
  have ho := blocked p.feasible b
  refine ⟨?_,?_,(Guarded.run_eq e A).trans (Guarded.run_optimal ho.1),ho⟩
  · rw [show Stored.unpack (Guarded.packAt A x.chosen x.active) = _ from he]
    exact (check_iff h _).mpr ok
  · dsimp only [Guarded.certify]
    rw [he]
    exact zero_found e h ok

theorem separation (e : F ≃ Fin q) (k : ℕ) (hk : 2 ≤ k) :
    let A := input F k (by omega)
    Admissible A ∧ Function.Injective (Dedup.word A) ∧
    2^(k-1) ≤ (measuredLate A).2 ∧
    Guarded.certify e A = some (zeros (3*k)) ∧
    Guarded.run e A = ((Stored.firstPhase A).path,(Stored.firstPhase A).chosen) ∧
    Optimal A (Guarded.run e A).2 ∧ (Guarded.run e A).2.card = k := by
  obtain ⟨ha,hi,_,_,_,_,hc⟩ := exponential F k hk
  obtain ⟨_,h0,h1,ho,hk'⟩ := first_exit e k (by omega)
  exact ⟨ha,hi,hc,h0,h1,by rw [h1]; exact ⟨ho,hk'⟩⟩

end UMP.WideExample
