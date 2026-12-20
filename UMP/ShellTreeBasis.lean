import UMP.ShellBeta
import UMP.ShellRelayBasis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# High-stage signed directions from actual forest edges

The inputs here are the inner edges and the table on true lower prefixes.
Each retained direction carries its edge and a single prefix index. No
elimination on vectors is used to generate new witnesses. The two-column
seed and the triangular extensions are the rules of static-forest-ja §3.
-/
namespace UMP.Shell.TreeBasis

open UMP.Restore UMP.Shell.Beta

variable {K I X V : Type} [Field K] [AddCommGroup V] [Module K V]
  {G T : I → I → Prop} {a : I → X → K} {v : I → V}

structure Pick (I X : Type) where
  src : I
  dst : I
  row : X

/-- The signed direction for one inner edge, using the SAME prefix at both ends. -/
def ray (a : I → X → K) (v : I → V) (p : Pick I X) : V :=
  a p.src p.row • v p.dst - a p.dst p.row • v p.src

def space (G : I → I → Prop) (a : I → X → K) (v : I → V) : Submodule K V :=
  Submodule.span K {w | ∃ p, G p.src p.dst ∧ ray a v p = w}

theorem eval_ray (f : V →ₗ[K] K) (p : Pick I X) :
    f (ray a v p) = 0 ↔ a p.src p.row * f (v p.dst) = a p.dst p.row * f (v p.src) := by
  simp [ray, sub_eq_zero]

theorem annihilate (f : V →ₗ[K] K) :
    f ∈ (space G a v).dualAnnihilator ↔ Vanishes G a (fun i => f (v i)) := by
  rw [Submodule.mem_dualAnnihilator]
  change space G a v ≤ LinearMap.ker f ↔ _
  rw [space, Submodule.span_le]
  constructor
  · intro h i j he x
    exact (eval_ray (a := a) (v := v) f ⟨i,j,x⟩).mp (h ⟨⟨i,j,x⟩,he,rfl⟩)
  · rintro h _ ⟨p,he,rfl⟩
    exact (eval_ray f p).mpr (h _ _ he p.row)

/-- Even if the retained live edges form only a spanning forest, and each
inactive vertex retains at most one live neighbour, *every* signed direction
is still spanned. The map from vertices to the output space may kill vertices. -/
theorem forest_span (sym : ∀ i j, G i j → G j i) (tsym : ∀ i j, T i j → T j i)
    (sub : ∀ i j, T i j → G i j)
    (connected : ∀ b, Keeps T a b → Keeps G a b)
    (marked : ∀ i, ¬Live a i → Flag G a i → Flag T a i) (v : I → V) :
    space T a v = space G a v := by
  apply Subspace.dualAnnihilator_inj.mp
  ext f
  rw [annihilate, annihilate]
  constructor
  · intro h
    obtain ⟨hz,hb⟩ := (summarize tsym).mp h
    exact (summarize sym).mpr ⟨fun i hi hf => hz i hi (marked i hi hf),
      fun i j hi hj same => hb i j hi hj (fun b t => same b (connected b t))⟩
  · exact fun h i j he => h i j (sub _ _ he)

def tree (es : List (I × I)) (i j : I) : Prop := (i,j) ∈ es ∨ (j,i) ∈ es

/-- All earlier witnesses avoid this vertex. -/
def Fresh (l : List (Pick I X)) (i : I) : Prop := ∀ p ∈ l, p.src ≠ i ∧ p.dst ≠ i

/-- Local rules in reverse insertion order. The dynamically generated predicate
q marks vertices pinned by nonterminals or by a seed. The test on one edge
is either a nonzero pivot plus proportionality, or a nonsingular two-row minor.
At a pinned parent there is no proportionality test. -/
inductive Build (a : I → X → K) (t : I → Bool) :
    List (I × I) → List (Pick I X) → (I → Prop) → Prop
  | start : Build a t [] [] (fun i => t i = false)
  | pass {es l q i j} (prev : Build a t es l q) (hi : q i) (hj : t j = false) :
      Build a t ((i,j)::es) l q
  | branch {es l q i j x} (prev : Build a t es l q) (hne : i ≠ j)
      (fresh : Fresh l j) (hj : t j = true) (hx : a i x ≠ 0)
      (test : q i ∨ ∀ y, minor (a i) (a j) x y = 0) :
      Build a t ((i,j)::es) (⟨i,j,x⟩::l) (fun k => q k ∨ k = j ∧ q i)
  | seed {es l q i j x y} (prev : Build a t es l q) (hne : i ≠ j)
      (fi : Fresh l i) (fj : Fresh l j) (hi : t i = true) (hj : t j = true)
      (hy : a i y ≠ 0) (det : minor (a i) (a j) x y ≠ 0) :
      Build a t ((i,j)::es) (⟨i,j,x⟩::⟨i,j,y⟩::l) (fun k => q k ∨ k = i ∨ k = j)

/-- For a live parent any chosen pivot row either suffices in the
proportional case, or extends to a two-row seed. -/
theorem test_or_seed {i j : I} {y : X} (hy : a i y ≠ 0) :
    (∀ x, minor (a i) (a j) y x = 0) ∨
    ∃ x, a i y ≠ 0 ∧ minor (a i) (a j) x y ≠ 0 := by
  by_cases h : ∀ x, minor (a i) (a j) y x = 0
  · exact Or.inl h
  · obtain ⟨x,hx⟩ := not_forall.mp h
    exact Or.inr ⟨x,hy,by simpa [minor, sub_eq_zero, eq_comm] using hx⟩

variable {es : List (I × I)} {l : List (Pick I X)} {q : I → Prop} {t : I → Bool}

theorem Build.actual (b : Build a t es l q) : ∀ p ∈ l, tree es p.src p.dst := by
  induction b with
  | start => simp
  | pass _ _ _ ih =>
    intro p hp
    exact (ih p hp).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  | branch _ _ _ _ _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact Or.inl List.mem_cons_self
    · exact (ih p hp).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  | seed _ _ _ _ _ _ _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact Or.inl List.mem_cons_self
    rcases List.mem_cons.mp hp with rfl|hp
    · exact Or.inl List.mem_cons_self
    · exact (ih p hp).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem Build.equations (b : Build a t es l q) (z : I → K)
    (zero : ∀ i, t i = false → z i = 0)
    (rows : ∀ p ∈ l, a p.src p.row * z p.dst = a p.dst p.row * z p.src) :
    (∀ i, q i → z i = 0) ∧ ∀ i j, (i,j) ∈ es → Balanced a z i j := by
  induction b with
  | start => exact ⟨zero, by simp⟩
  | @pass es l q i j _ hi hj ih =>
    obtain ⟨pin,old⟩ := ih rows
    refine ⟨pin, ?_⟩
    intro u w hw
    rcases List.mem_cons.mp hw with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      intro x
      rw [pin _ hi, zero _ hj, mul_zero, mul_zero]
    · exact old u w h
  | @branch es l q i j x _ _ _ _ hx test ih =>
    obtain ⟨pin,old⟩ := ih (fun p hp => rows p (List.mem_cons_of_mem _ hp))
    have row : a i x * z j = a j x * z i := rows _ List.mem_cons_self
    have step : q i → z j = 0 := by
      intro hi
      rw [pin _ hi,mul_zero] at row
      exact (mul_eq_zero.mp row).resolve_left hx
    constructor
    · rintro k (h|⟨rfl,h⟩)
      · exact pin k h
      · exact step h
    intro u w hw
    rcases List.mem_cons.mp hw with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      intro y
      rcases test with hi|prop
      · rw [pin _ hi,step hi,mul_zero,mul_zero]
      · apply mul_left_cancel₀ hx
        calc
          _ = a u y * (a u x * z w) := by ring
          _ = (a u y * a w x) * z u := by rw [row]; ring
          _ = _ := by rw [← sub_eq_zero.mp (prop y)]; ring
    · exact old u w h
  | @seed es l q i j x y _ _ _ _ _ _ hy det ih =>
    obtain ⟨pin,old⟩ := ih (fun p hp =>
      rows p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
    have row : a i x * z j = a j x * z i := rows _ List.mem_cons_self
    have row' : a i y * z j = a j y * z i := rows _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have zi : z i = 0 := by
      by_contra hn
      apply det
      apply sub_eq_zero.mpr
      apply mul_right_cancel₀ hn
      rw [mul_assoc, mul_assoc, ← row', ← row]
      ring
    have zj : z j = 0 := by
      rw [zi,mul_zero] at row'
      exact (mul_eq_zero.mp row').resolve_left hy
    constructor
    · rintro k (h|rfl|rfl)
      · exact pin k h
      · exact zi
      · exact zj
    intro u w hw
    rcases List.mem_cons.mp hw with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      intro y
      rw [zi,zj,mul_zero,mul_zero]
    · exact old u w h

/-- Basis rows can be projected to any space, including a relabelling of
terminal coordinates or the inclusion into a direct sum of child spaces. -/
theorem Build.span (b : Build a t es l q) (v : I → V)
    (zero : ∀ i, t i = false → v i = 0) :
    Submodule.span K (Set.range (l.map (ray a v)).get) = space (tree es) a v := by
  apply Subspace.dualAnnihilator_inj.mp
  ext f
  rw [annihilate, Submodule.mem_dualAnnihilator]
  change Submodule.span K _ ≤ LinearMap.ker f ↔ _
  rw [Submodule.span_le, Relay.get_span]
  constructor
  · intro hf
    have eqns := (b.equations (fun i => f (v i))
      (fun i hi => by rw [zero i hi,map_zero])
      (fun p hp => (eval_ray f p).mp (hf (List.mem_map_of_mem hp)))).2
    rintro i j (h|h)
    · exact eqns i j h
    · exact (eqns j i h).symm
  · rintro h w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    exact (eval_ray f p).mpr (h _ _ (b.actual p hp) p.row)

variable [DecidableEq I]

/-- Nonterminals have no output coordinate. -/
def axis (K : Type) [Field K] (t : I → Bool) (i : I) : I → K :=
  if t i then Pi.single i 1 else 0

def out (a : I → X → K) (t : I → Bool) (l : List (Pick I X)) : List (I → K) :=
  l.map (ray a (axis K t))

theorem support (p : Pick I X) {k : I} (h : p.src ≠ k ∧ p.dst ≠ k) :
    ray a (axis K t) p k = 0 := by
  simp [ray,axis,apply_ite (fun f : I → K => f k),h.1.symm,h.2.symm]

theorem Fresh.vanish {i : I} (h : Fresh l i) {w : I → K}
    (hw : w ∈ Submodule.span K (Set.range (out a t l).get)) : w i = 0 := by
  have hz : Submodule.span K (Set.range (out a t l).get) ≤
      LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : I => K) i) := by
    rw [Submodule.span_le, Relay.get_span]
    intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact support p (h p hp)
  exact hz hw

theorem fresh_pivot {i j : I} {x : X} (hne : i ≠ j) (fresh : Fresh l j)
    (hj : t j = true) (hx : a i x ≠ 0) :
    ray a (axis K t) ⟨i,j,x⟩ ∉ Submodule.span K (Set.range (out a t l).get) := by
  intro h
  have e := fresh.vanish h
  simp [ray, axis, apply_ite (fun f : I → K => f j), hj, hne.symm, hx] at e

/-- One linear test suffices to separate the other row of the seed from
the old span together with the first pivot, including characteristic two. -/
theorem fresh_minor {i j : I} {x y : X} (hne : i ≠ j) (fi : Fresh l i) (fj : Fresh l j)
    (hi : t i = true) (hj : t j = true) (det : minor (a i) (a j) x y ≠ 0) :
    ray a (axis K t) ⟨i,j,x⟩ ∉
      Submodule.span K (Set.range (out a t (⟨i,j,y⟩::l)).get) := by
  let pr : I → (I → K) →ₗ[K] K := fun k => LinearMap.proj k
  let f : (I → K) →ₗ[K] K := a i y • pr i + a j y • pr j
  have eval (s : X) : f (ray a (axis K t) ⟨i,j,s⟩) = minor (a i) (a j) s y := by
    simp [f,pr,ray,axis,hi,hj,hne,hne.symm,minor]
    ring
  have hz : Submodule.span K (Set.range (out a t (⟨i,j,y⟩::l)).get) ≤ LinearMap.ker f := by
    rw [Submodule.span_le, Relay.get_span]
    intro v hv
    rcases List.mem_cons.mp (show v ∈ ray a (axis K t) ⟨i,j,y⟩ :: out a t l from hv)
      with rfl|h
    · exact (eval y).trans (sub_self _)
    · have hw : v ∈ Submodule.span K (Set.range (out a t l).get) := by
        rw [Relay.get_span]
        exact Submodule.subset_span h
      simp [LinearMap.mem_ker, f, pr, fi.vanish hw, fj.vanish hw]
  intro h
  exact det ((eval x).symm.trans (hz h))

theorem Build.independent (b : Build a t es l q) :
    LinearIndependent K (out a t l).get := by
  induction b with
  | start =>
    change LinearIndependent K (([] : List (I → K)).get : Fin 0 → I → K)
    exact linearIndependent_empty_type (ι := Fin 0)
  | pass _ _ _ ih => exact ih
  | branch _ hne fresh hj hx _ ih =>
    exact Relay.cons_independent _ ih (fresh_pivot hne fresh hj hx)
  | seed _ hne fi fj hi hj hy det ih =>
    exact Relay.cons_independent _
      (Relay.cons_independent _ ih (fresh_pivot hne fj hj hy))
      (fresh_minor hne fi fj hi hj det)

/-- The stored rows are independent, span every direction in the original
graph, and refer to actual edges there, not just pairs in its transitive closure. -/
theorem Build.basis (b : Build a t es l q)
    (sym : ∀ i j, G i j → G j i) (sub : ∀ i j, tree es i j → G i j)
    (connected : ∀ c, Keeps (tree es) a c → Keeps G a c)
    (marked : ∀ i, ¬Live a i → Flag G a i → Flag (tree es) a i) :
    LinearIndependent K (out a t l).get ∧
    Submodule.span K (Set.range (out a t l).get) = space G a (axis K t) ∧
    (∀ p ∈ l, G p.src p.dst) :=
  ⟨b.independent, (b.span _ (fun _ h => by simp [axis,h])).trans
    (forest_span sym (fun _ _ h => Or.symm h) sub connected marked _),
    fun p hp => sub _ _ (b.actual p hp)⟩

end UMP.Shell.TreeBasis
