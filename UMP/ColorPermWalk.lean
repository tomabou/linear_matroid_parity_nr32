import UMP.ColorPerm
import UMP.ColorPermForest

/-!
# Permutation equations solved by a labelled graph traversal

After visiting the graph, tabulate all disallowed representative
colors and query them by set membership. The walk bound counts
popped entries. The other estimates count candidate color tests,
stored forbidden entries, Boolean clauses and search events. They
exclude the implementation costs of the sets, maps and permutations.
-/

namespace UMP.ColorPerm.Walk
open ColorSat (Clause)

variable {V D : Type} [DecidableEq V] [DecidableEq D]
    {C : List (Clause V D)} {P : List (Edge V D)} {values : List D} {f : V → D}

def forbidden (values : List D) (U : List (V × Equiv.Perm D)) : Finset (V × D) :=
  (((U ×ˢ values).filter (fun p => p.2 != p.1.2 p.2)).map fun p => (p.1.1,p.2)).toFinset

def table (values : List D) (U : List (V × Equiv.Perm D)) : V → D → Bool :=
  let S := forbidden values U
  fun i d => decide ((i,d) ∉ S)

theorem table_eq (hv : ∀ d, d ∈ values) (U : List (V × Equiv.Perm D)) :
    table values U = allowed U := by
  funext i d
  apply Bool.eq_iff_iff.mpr
  rw [allowed_iff,table,decide_eq_true_eq,forbidden,List.mem_toFinset]
  constructor
  · intro h z hz he
    by_contra ha
    apply h
    refine List.mem_map.mpr ⟨(z,d),?_,by simp [he]⟩
    exact List.mem_filter.mpr ⟨List.mem_product.mpr ⟨hz,hv _⟩,by simp [ha]⟩
  · intro h hn
    obtain ⟨⟨z,c⟩,hz,he⟩ := List.mem_map.mp hn
    simp only [List.mem_filter,List.mem_product,bne_iff_ne] at hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact hz.2 (h _ hz.1.1 rfl)

theorem forbidden_size (values : List D) (U : List (V × Equiv.Perm D)) :
    (forbidden values U).card ≤ U.length*values.length := by
  unfold forbidden
  rw [← List.length_product]
  apply le_trans (List.toFinset_card_le _)
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem reduce_iff (C : List (Clause V D)) (P : List (Edge V D)) (g : V → D) :
    let σ := (build P).1
    ColorDomain.Sat (clauses σ C) (allowed (restrictions σ P)) g ↔ Sat C P (decode σ g) := by
  intro σ
  rw [ColorDomain.Sat,clauses_iff,allowed_of_joined σ P g (build_spec P).1,Sat]

theorem reduce_complete (h : Sat C P f) :
    let σ := (build P).1
    ColorDomain.Sat (clauses σ C) (allowed (restrictions σ P)) f := by
  dsimp only
  apply (reduce_iff C P f).mpr
  rw [(build_spec P).2.1 f h.2]
  exact h

def encode (values : List D) (C : List (Clause V D)) (P : List (Edge V D)) :=
  let σ := (build P).1
  let U := restrictions σ P
  ColorDomain.encode values (U.map Prod.fst) (clauses σ C) (table values U)

theorem encode_length (values : List D) (C : List (Clause V D)) (P : List (Edge V D)) :
    (encode values C P).length ≤ (1+2*values.length)*C.length + values.length*P.length := by
  unfold encode
  let U := restrictions (build P).1 P
  simpa only [List.length_map,clauses_length,restrictions_length,U] using
    (ColorDomain.encode_length values (U.map Prod.fst) (clauses (build P).1 C) (table values U))

theorem run_count (values : List D) (C : List (Clause V D)) (P : List (Edge V D)) :
    2*(TwoSat.Parallel.run (encode values C P)).2 ≤
      12*((1+2*values.length)*C.length + values.length*P.length) :=
  (TwoSat.Parallel.run_count _).trans (Nat.mul_le_mul_left _ (encode_length values C P))

/-- Combined count of traversal entries, candidate fixed-point tests,
stored forbidden colors, emitted Boolean clauses, and charged search
events. The estimate applies even if the domain check fails early. -/
theorem count (values : List D) (C : List (Clause V D)) (P : List (Edge V D)) :
    let U := restrictions (build P).1 P
    let E := encode values C P
    (build P).2 + (U ×ˢ values).length + (forbidden values U).card +
      E.length + 2*(TwoSat.Parallel.run E).2 ≤
      13*((1+2*values.length)*C.length) + 3*P.length + 15*(values.length*P.length) := by
  intro U E
  have hf := forbidden_size values U
  have hu : U.length = P.length := restrictions_length _ _
  rw [List.length_product,hu,Nat.mul_comm P.length]
  rw [hu,Nat.mul_comm] at hf
  have h₁ := build_count P
  have h₂ := encode_length values C P
  have h₃ := run_count values C P
  unfold E
  omega

variable [Inhabited D]

def solve (values : List D) (C : List (Clause V D)) (P : List (Edge V D)) : Option (V → D) :=
  let σ := (build P).1
  let U := restrictions σ P
  (ColorDomain.solve values (U.map Prod.fst) (clauses σ C) (table values U)).map (decode σ)

theorem solve_spec (values : List D) (hv : ∀ d, d ∈ values)
    (C : List (Clause V D)) (P : List (Edge V D)) :
    match solve values C P with
    | some f => Sat C P f
    | none => ∀ f, ¬ Sat C P f := by
  let σ := (build P).1
  let U := restrictions σ P
  have hs := ColorDomain.solve_spec values hv (U.map Prod.fst) (covered U) (clauses σ C)
  dsimp only [solve]
  rw [table_eq hv]
  generalize hq : ColorDomain.solve values (U.map Prod.fst) (clauses σ C) (allowed U) = q at hs ⊢
  cases q with
  | none => exact fun f h => hs f (reduce_complete h)
  | some g => exact (reduce_iff C P g).mp hs

theorem sound (hv : ∀ d, d ∈ values) (h : solve values C P = some f) :
    Sat C P f := by
  have hs := solve_spec values hv C P
  rw [h] at hs
  exact hs

theorem complete (hv : ∀ d, d ∈ values) (h : Sat C P f) :
    ∃ g, solve values C P = some g := by
  have hs := solve_spec values hv C P
  cases he : solve values C P with
  | some g => exact ⟨g,rfl⟩
  | none =>
    rw [he] at hs
    exact False.elim (hs f h)

theorem unsat_iff (hv : ∀ d, d ∈ values) :
    solve values C P = none ↔ ∀ f, ¬ Sat C P f := by
  constructor
  · intro he
    have hs := solve_spec values hv C P
    rw [he] at hs
    exact hs
  · intro h
    cases e : solve values C P with
    | none => rfl
    | some g => exact (h g (sound hv e)).elim

end UMP.ColorPerm.Walk
