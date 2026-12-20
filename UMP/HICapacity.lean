import UMP.HIReserveProof
import UMP.HISimpleSteps

/-!
# The actual padded input never wraps its reserve counter

The original 2n endpoints suffice for the potential, so the existing
allocation of 2n+r+1 slots has slack. No field size or rank bound is
used in the proof of non-reuse.
-/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers
variable {F : Type} {n r a N : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}

theorem setup_bank (bound : 2*n ≤ N) : (setup s Z N).Bank := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩
  · intro i b
    simp [setup]
  · intro i j lt le b e eq
    rw [input_size] at le
    have same : Fin.ofNat (N+1) j = Fin.ofNat (N+1) i := by
      exact congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj eq))
    have h := congrArg Fin.val same
    change j % (N+1) = i % (N+1) at h
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
    omega

variable [Field F] [DecidableEq F] {A : PairMatrix F r n}

theorem setup_supply (A : PairMatrix F r n) (s : UMP.Selection n) (N : ℕ) :
    let c := setup s (Blocks.active A s) N
    c.Supply (c.start (chartAt A s N)) := by
  apply Supply.start
  · intro i b
    simp [setup]
  · rintro i b (⟨j,a⟩|z|d) <;> simp [Adj,chartAt,fill,setup]

theorem metered_capacity (hs : Independent A s) (bound : 2*n ≤ N)
    {P : State (Vertex n r (N+1)) F → Prop}
    (law : (setup s (Blocks.active A s) N).GeometryLaw P)
    (low : (setup s (Blocks.active A s) N).LowApart P)
    (entries : (setup s (Blocks.active A s) N).Entries P)
    (ok : P ((setup s (Blocks.active A s) N).start (chartAt A s N))) (k : ℕ) :
    let c := setup s (Blocks.active A s) N
    let z := execute A s N k
    z.1 = c.before (chartAt A s N) k ∧ z.2 ≤ 3*(2*n)*r ∧
      z.1.state.used + (c.inputBlocks z.1.state).card ≤ 2*n ∧
      c.Space z.1.state ∧ Ensures (Pause A s N k) (c.model.Hit P) z.1 := by
  let c := setup s (Blocks.active A s) N
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have inv := law.recover (setup_bank bound) ne
  have initial := setup_supply A s N
  obtain ⟨eq,cost,res⟩ := metered_from_arms hs inv
    (fun {_ _ _ _} h => low h.1) (fun {_ _ _ _} h => entries h.1) ⟨ok,initial⟩ k
  have supply : c.Supply (execute A s N k).1.state := by
    rw [eq]
    exact (inv.finish ⟨ok,initial⟩ k).2
  have lim := supply.credit.bound
  simp only [c,input_size] at lim
  refine ⟨eq,cost,lim,supply.space (setup_bank bound),?_⟩
  cases e : (execute A s N k).1 with
  | done t => rwa [e] at res
  | hit t j x y =>
    rw [e] at res
    exact ⟨res.1.1,res.2⟩

theorem fastStep_of_geometry (ha : 1 ≤ a) (hs : Ready A a s)
    {P : State (Vertex n r (2*n+r+1)) F → Prop}
    (law : (setup s (Blocks.active A s) (2*n+r)).GeometryLaw P)
    (low : (setup s (Blocks.active A s) (2*n+r)).LowApart P)
    (entries : (setup s (Blocks.active A s) (2*n+r)).Entries P)
    (ok : P ((setup s (Blocks.active A s) (2*n+r)).start (chartAt A s (2*n+r)))) :
    let z := fastStep A a s
    Segment A s (a+1) z.1 ∧ z.2 ≤ 3*(2*n)*r :=
  fastStep_from_arms ha hs (law.recover (setup_bank (Nat.le_add_right _ _))
    (fun y hy => (setup_lines.distinct y hy).symm))
    (fun {_ _ _ _} h => low h.1) (fun {_ _ _ _} h => entries h.1)
    ⟨ok,setup_supply _ _ _⟩

end UMP.HI.Reverse
