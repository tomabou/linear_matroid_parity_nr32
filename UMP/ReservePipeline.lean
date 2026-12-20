import UMP.ReserveWalk

/-!
# A complete run with representative insertions

The shortlists can change tie-breaking. We prove that the actual route
is shortest at every step and bound the length of its own late segment.
-/

namespace UMP.Reserve
open Layers Dictionary
open Certified (Trace branch decision)
open Layered (cutoff)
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

omit [DecidableEq F] in
theorem tail_bound {A : PairMatrix F r n} {s u : Selection n} {l : List (Selection n)}
    (hs : Ready A (cutoff r) s) (h : Route A s l u) : l.length ≤ r.sqrt := by
  have hc := h.length
  have b : l.length * (2*cutoff r+2) ≤ r := by
    by_cases he : l = []
    · simp [he]
    · obtain ⟨t,g⟩ : ∃ t, Gain A s t := by
        by_contra hn
        have ho := (optimal_iff_no_gain hs.1).mpr hn
        have hh := ho.2 _ h.optimal.1
        have := List.length_pos_iff.mpr he
        omega
      obtain ⟨v,hv,_⟩ := nearest g
      have hd := hs.2 _ hv.1
      have hu := gap hs.1 hv h.optimal
      rw [hc, Nat.add_sub_cancel_left] at hu
      exact (Nat.mul_le_mul_left _ (by omega)).trans hu
  by_contra! hn
  have hd : r.sqrt+1 ≤ 2*cutoff r+2 := by unfold cutoff; omega
  exact (Nat.lt_succ_sqrt r).not_ge ((Nat.mul_le_mul hn hd).trans b)

theorem stages_spec (e : F ≃ Fin q) (A : PairMatrix F r n) :
    let t := stages e A (Stored.fast A)
    Route A ∅ t.answer.1 t.answer.2 ∧
    (∀ u ∈ t.requests, Independent A u) ∧
    t.requests.length ≤ 2*r.sqrt + 1 := by
  have hx : Ready A 2 (Stored.fast A).2 ∧
      (∀ {l u}, Route A (Stored.fast A).2 l u → Route A ∅ ((Stored.fast A).1 ++ l) u) := by
    rw [Stored.fast_eq]
    obtain ⟨h1,h2,h3⟩ := Three.numerical_spec_field A
    exact ⟨⟨h1,h2⟩,h3⟩
  let z := sweep e A (cutoff r - 2) 2 true (Stored.fast A).2
  let y := sweep e A (r/2 - cutoff r) (cutoff r) true z.answer.2
  obtain ⟨hz,hzv⟩ := sweep_spec e (cutoff r-2) 2 true (by decide) hx.1
  rw [show 2 + (cutoff r-2) = cutoff r by unfold cutoff; omega] at hz
  obtain ⟨hy,hyv⟩ := sweep_spec e (r/2-cutoff r) (cutoff r) true
    (by unfold cutoff; omega) hz.ready
  have ho := hy.ready.optimal (by simp only [skip,decide_eq_true_eq]; omega)
  have hr : Route A z.answer.2 y.answer.1 y.answer.2 := by
    have hj := hy.join (Route.halt hy.ready.1 ((optimal_iff_no_gain hy.ready.1).mp ho))
    simpa only [List.append_nil] using hj
  refine ⟨?_,fun u hu => ?_,?_⟩
  · dsimp only [stages]
    rw [List.append_assoc]
    exact hx.2 (hz.join hr)
  · exact (List.mem_append.mp hu).elim (hzv u) (hyv u)
  · have c₁ : z.requests.length ≤ cutoff r - 2 := (sweep_count e A _ _ _ _).1
    have c₂ : y.requests.length ≤ true.toNat + y.answer.1.length := (sweep_count e A _ _ _ _).2
    rw [Bool.toNat_true] at c₂
    have hl := tail_bound hz.ready hr
    change (z.requests ++ y.requests).length ≤ _
    rw [List.length_append]
    unfold cutoff at c₁
    omega

theorem checked (e : F ≃ Fin q) (A : PairMatrix F r n) :
    let t := pipeline e A
    Route A ∅ t.answer.1 t.answer.2 ∧
    (∀ u ∈ t.requests, Independent A u) ∧
    t.requests.length ≤ 2*r.sqrt + 2 := by
  have hh := (Guarded.initial_spec A).1
  dsimp only [pipeline]
  split
  · obtain ⟨he,hv,hc⟩ := stages_spec e A
    refine ⟨he,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hm
      · exact hh.feasible
      · exact hv _ hm
    · change ((Stored.firstPhase A).chosen ::
        (stages e A (Stored.fast A)).requests).length ≤ _
      rw [List.length_cons]
      omega
  · next h =>
    have ho := (decision e A).2 h
    have hr := hh.join (Route.halt ho.1 ((optimal_iff_no_gain ho.1).mp ho))
    rw [List.append_nil] at hr
    exact ⟨hr,by simp [hh.feasible],by simp⟩

def solve (e : F ≃ Fin q) (A : PairMatrix F r n) :=
  let c := Dedup.compression e A
  c.lift (pipeline e c.reduced).answer.2

theorem solve_optimal (e : F ≃ Fin q) (A : PairMatrix F r n) :
    Optimal A (solve e A) :=
  ((Dedup.compression e A).from_empty (checked e _).1).1.optimal

end UMP.Reserve
