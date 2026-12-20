import UMP.CertifiedWalk

/-!
# Frequency of the certificate calls along the exact route

The first call uses the dictionary after the singleton sweep. If that
fails, the next calls occur at the cutoff and at changed selections
before or after the cutoff. The trace never counts a successful
augmentation as a certificate.
-/

namespace UMP.Certified
open Layers Layered Dictionary Cover

variable {F : Type} [Field F] [DecidableEq F] {q r n : ℕ}

def stages (e : F ≃ Fin q) (A : PairMatrix F r n)
    (x : List (Selection n) × Selection n) : Trace n :=
  let z := sweep e A (cutoff r - 2) 2 true x.2
  let y := sweep e A (r/2 - cutoff r) (cutoff r) true z.answer.2
  ⟨((x.1 ++ z.answer.1) ++ y.answer.1,y.answer.2),z.requests ++ y.requests⟩

def pipeline (e : F ≃ Fin q) (A : PairMatrix F r n) : Trace n :=
  let x := Stored.firstPhase A
  let M := Guarded.packAt A x.chosen x.active
  if branch e (Stored.unpack M) = .resume then
    let y := Stored.iterate (r/2+1) x.chosen x.active M
    let z := stages e A (x.path ++ y.1,y.2)
    ⟨z.answer,x.chosen :: z.requests⟩
  else ⟨(x.path,x.chosen),[x.chosen]⟩

theorem stages_spec (e : F ≃ Fin q) (A : PairMatrix F r n) :
    let t := stages e A (Stored.fast A)
    t.answer = Layered.run A ∧
    (∀ u ∈ t.requests, Independent A u) ∧
    t.requests.length ≤ 2*r.sqrt + 1 := by
  have hx : Ready A 2 (Stored.fast A).2 := by
    rw [Stored.fast_eq]
    obtain ⟨h1,h2,_⟩ := Three.numerical_spec_field A
    exact ⟨h1,h2⟩
  let z := sweep e A (cutoff r - 2) 2 true (Stored.fast A).2
  let y := sweep e A (r/2 - cutoff r) (cutoff r) true (early A).2
  obtain ⟨hz,hzv⟩ := sweep_eq e (cutoff r-2) 2 true hx
  have ha : z.answer.2 = (early A).2 := by
    exact (congrArg Prod.snd hz).trans rfl
  obtain ⟨hy,hyv⟩ := sweep_eq e (r/2-cutoff r) (cutoff r) true (early_spec A).1
  dsimp only [stages]
  change z.answer = _ at hz
  change y.answer = late A at hy
  rw [show (sweep e A (cutoff r-2) 2 true (Stored.fast A).2).answer.2 = _ from ha]
  constructor
  · change (((Stored.fast A).1 ++ z.answer.1) ++ y.answer.1,y.answer.2) = _
    rw [hz,hy]
    rfl
  refine ⟨fun u hu => ?_,?_⟩
  · exact (List.mem_append.mp hu).elim (hzv u) (hyv u)
  · have c₁ : z.requests.length ≤ cutoff r - 2 := (sweep_count e A _ _ _ _).1
    have c₂ : y.requests.length ≤ true.toNat + y.answer.1.length := (sweep_count e A _ _ _ _).2
    rw [hy,Bool.toNat_true] at c₂
    have hl := (long_count A).2
    change (z.requests ++ y.requests).length ≤ _
    rw [List.length_append]
    unfold cutoff at c₁
    omega

theorem checked (e : F ≃ Fin q) (A : PairMatrix F r n) :
    let t := pipeline e A
    t.answer = Layered.run A ∧
    (∀ u ∈ t.requests, Independent A u) ∧
    t.requests.length ≤ 2*r.sqrt + 2 := by
  have hh := (Guarded.initial_spec A).1.feasible
  dsimp only [pipeline]
  split
  · obtain ⟨he,hv,hc⟩ := stages_spec e A
    refine ⟨he,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hm
      · exact hh
      · exact hv _ hm
    · change ((Stored.firstPhase A).chosen ::
        (stages e A (Stored.fast A)).requests).length ≤ _
      rw [List.length_cons]
      omega
  · next h =>
    have ho := (decision e A).2 h
    exact ⟨(Guarded.run_optimal ho).symm,by simp [hh],by simp⟩

theorem route_checked (e : F ≃ Fin q) (A : PairMatrix F r n) :
    Route A ∅ (pipeline e A).answer.1 (pipeline e A).answer.2 := by
  rw [(checked e A).1]
  exact Layered.route A

def solve (e : F ≃ Fin q) (A : PairMatrix F r n) :=
  let c := Dedup.compression e A
  let z := pipeline e c.reduced
  c.lift z.answer.2

theorem solve_eq (e : F ≃ Fin q) (A : PairMatrix F r n) :
    solve e A = Algorithm.solve e A := by
  simp only [solve,Algorithm.solve,Algorithm.run,(checked e _).1]

theorem solve_optimal (e : F ≃ Fin q) (A : PairMatrix F r n) :
    Optimal A (solve e A) := by
  rw [solve_eq]
  exact Algorithm.optimal e A

end UMP.Certified
