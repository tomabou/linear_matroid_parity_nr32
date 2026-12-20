import UMP.ShellTreeBasisExist
import UMP.ShellLiveTransfer

/-!
# True single-prefix witnesses for a fitted layer

The compact table need only be exact on linear tests. In particular its
rows need not themselves be supports. We recover an independent family on
the retained edges with actual lower supports, and prove equivalence to the
whole system of signed equations, with a bound by the number of terminals.
-/
namespace UMP.Shell.TreeBasis

variable {K I X : Type} [Field K] [DecidableEq I]
    {a : I → X → K} {t : I → Bool} {l : List (Pick I X)}

theorem width [Fintype I] (ind : LinearIndependent K (out a t l).get) :
    l.length ≤ Fintype.card {i // t i = true} := by
  let w : {i // t i = true} → I → K := fun i => axis K t i.val
  let W := Submodule.span K (Set.range w)
  have inside (i : I) : axis K t i ∈ W := by
    cases h : t i with
    | false => simp [axis,h]
    | true => exact Submodule.subset_span ⟨⟨i,h⟩,rfl⟩
  have sub : Submodule.span K (Set.range (out a t l).get) ≤ W := by
    rw [Submodule.span_le,Relay.get_span]
    intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact W.sub_mem (W.smul_mem _ (inside p.dst)) (W.smul_mem _ (inside p.src))
  have le := (Submodule.finrank_mono sub).trans (finrank_range_le_card (R := K) w)
  rw [finrank_span_eq_card ind,Fintype.card_fin] at le
  simpa only [out,List.length_map] using le

theorem nonzero (ind : LinearIndependent K (out a t l).get)
    (p : Pick I X) (hp : p ∈ l) : ray a (axis K t) p ≠ 0 := by
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp
    (show ray a (axis K t) p ∈ out a t l from List.mem_map_of_mem hp)
  exact hk ▸ ind.ne_zero k

end UMP.Shell.TreeBasis

namespace UMP.Shell.Phase

open UMP.Connect UMP.Shell.TreeBasis
variable {K E X I R V U : Type} [Field K] [AddCommGroup X] [Module K X] [DecidableEq E]
    {L : Layer K E X I (V ⊕ U)} {z : Frame E X I (V ⊕ U) R}

/-- Only admitted supports are eligible for picking. -/
def Layer.prefixRows (L : Layer K E X I (V ⊕ U)) (P : Finset E) (i : I)
    (Y : {S // L.lower.admits P S}) : K := L.entry i (L.lower.value Y.val)

theorem Fits.prefixSpan (h : Fits L z) (T : I → I → Prop) {W : Type}
    [AddCommGroup W] [Module K W] (v : I → W) :
    space T (L.prefixRows z.fixed) v = space T (L.incoming z) v := by
  apply Subspace.dualAnnihilator_inj.mp
  ext f
  rw [annihilate,annihilate]
  constructor
  · intro hv i j e
    apply (h.ratio i j _).mp
    exact fun Y hy => hv i j e ⟨Y,hy⟩
  · intro hv i j e Y
    exact (h.ratio i j _).mpr (hv i j e) Y.val Y.property

variable [Fintype R] [DecidableEq K]

/-- The numerical graph on entry numbers, including the direct contacts. -/
def Layer.high (L : Layer K E X I (V ⊕ U)) (z : Frame E X I (V ⊕ U) R)
    (G : Graph V U) (D : I → I → Prop) :=
  Beta.Plus D ((L.stage z).raw G).Adj (L.transfer z) Prod.fst

theorem Fits.high (h : Fits L z) (G : Graph V U) (D : I → I → Prop) (i j : I) :
    L.high z G D i j ↔ D i j ∨ L.lifted z.fixed G i j := by
  rw [h.lifted]
  rfl

/-- An independent family of signed directions from retained true edges
which imposes exactly (4.4). The lower support of each direction is nonzero.
In particular this does not assume that an arbitrary compact frame is true. -/
theorem Fits.prefixBasis [Fintype I] [DecidableEq I] (h : Fits L z)
    (G : Graph V U) {D T : I → I → Prop}
    (sym : ∀ i j, D i j → D j i) (tsym : ∀ i j, T i j → T j i)
    (sub : ∀ i j, T i j → L.high z G D i j)
    (connected : ∀ c, Beta.Keeps T (L.incoming z) c → Beta.Keeps (L.high z G D) (L.incoming z) c)
    (marked : ∀ i, ¬Beta.Live (L.incoming z) i →
      Beta.Flag (L.high z G D) (L.incoming z) i → Beta.Flag T (L.incoming z) i)
    (t : I → Bool) :
    ∃ l : List (Pick I {S // L.lower.admits z.fixed S}),
      l.length ≤ Fintype.card {i // t i = true} ∧
      (∀ p ∈ l, T p.src p.dst ∧ (D p.src p.dst ∨ L.lifted z.fixed G p.src p.dst) ∧
        L.lower.value p.row.val ≠ 0 ∧ ray (L.prefixRows z.fixed) (axis K t) p ≠ 0) ∧
      LinearIndependent K (out (L.prefixRows z.fixed) t l).get ∧
      (∀ f : (I → K) →ₗ[K] K,
        f ∈ (Submodule.span K (Set.range (out (L.prefixRows z.fixed) t l).get)).dualAnnihilator ↔
        L.equations z.fixed G D (fun i => f (axis K t i))) := by
  obtain ⟨l,actual,ind,span⟩ := exists_basis tsym (L.prefixRows z.fixed) t
  refine ⟨l,width ind,?_,ind,?_⟩
  · intro p hp
    have nz := nonzero ind p hp
    refine ⟨actual p hp,(h.high G D _ _).mp (sub _ _ (actual p hp)),?_,nz⟩
    intro zero
    apply nz
    simp [ray,Layer.prefixRows,zero]
  · intro f
    have hs : ∀ i j, L.high z G D i j → L.high z G D j i := Beta.plus_symm sym
    rw [span,h.prefixSpan,forest_span hs tsym sub connected marked,annihilate,h.beta]
    rfl

end UMP.Shell.Phase
