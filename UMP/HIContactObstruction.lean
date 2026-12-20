import UMP.HIContactScan
import UMP.HIPathProofCircuit
import UMP.HIFreezeProofEdges
import UMP.HIDryContact

/-!
# No empty wave without a monochromatic alternating cycle

The reference term is obtained from the two actual search paths and the
unused dummy diagonals. Both terms of the obstruction are tight, with
the very same scan history and contact cursor. Neither a matching nor
a frozen dual is a hypothesis of the resulting input theorem.
-/

namespace UMP.Frozen.Selection
open Finset
variable {V ι F : Type} [Fintype ι] [DecidableEq ι] [DecidableEq V] [Field F]
  {L : Selection V ι} {A : V → V → F} {σ τ : Equiv.Perm ι} {U : Finset ι}

theorem Circuit.one_grade (c : L.Circuit A σ τ U) (nz : L.term A τ ≠ 0)
    {g : V → ℤ} (a : ∀ i, g (L.row (σ i)) = g (L.col i))
    (b : ∀ i, g (L.row (τ i)) = g (L.col i)) :
    2 ≤ U.card ∧ ∃ d, ∀ i ∈ U, g (L.col i) = d ∧ g (L.row (σ i)) = d := by
  obtain ⟨j,hj⟩ := c.nonempty
  obtain ⟨k,hk,hjk⟩ := c.inside _ hj
  have ne : j ≠ k := fun e => c.moves j hj (hjk.trans (congrArg σ e.symm))
  have sub : ({j,k} : Finset ι) ⊆ U :=
    insert_subset hj (singleton_subset_iff.mpr hk)
  have two := card_le_card sub
  rw [card_pair ne] at two
  let W := U.filter fun i => g (L.col i) = g (L.col j)
  have eq : W = U := by
    apply c.minimal W (filter_subset _ _) ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
    intro i hi
    obtain ⟨m,v⟩ := mem_filter.mp hi
    obtain ⟨u,hu,e⟩ := c.inside i m
    refine ⟨u,mem_filter.mpr ⟨hu,?_⟩,fun h => c.moves i m (e.trans (congrArg σ h.symm)),?_⟩
    · rw [← a,← e,b,v]
    · rw [← e]
      exact L.term_nonzero nz (e := L.edge τ i) (mem_image_of_mem _ (mem_univ _))
  refine ⟨two,g (L.col j),fun i hi => ?_⟩
  have matchGrade := (mem_filter.mp (show i ∈ W from eq.symm ▸ hi)).2
  exact ⟨matchGrade,(a i).trans matchGrade⟩

end UMP.Frozen.Selection

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset Frozen Model.Frame Augment
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_term (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : Frozen.Selection (Vertex n r (N+1)) ι} (sel : L.vertices = footprint t x y)
    (cols : ∀ i, (setup s (Blocks.active A s) N).base (L.col i) = false) :
    ∃ σ, L.term t.A σ ≠ 0 := by
  obtain ⟨M,h,nz⟩ := hit_matches hs bound hit
  rw [← sel] at h
  obtain ⟨σ,_,ok⟩ := Frozen.Selection.term_of_matching h cols
    (outer_data hs bound hit).core.bi nz
  exact ⟨σ,ok⟩

def Obstruction (c : Config (Vertex n r (N+1))) (t : State (Vertex n r (N+1)) F)
    (j : ℕ) (x y : Vertex n r (N+1)) : Prop :=
  let D := (c.frozen t j).positivePart
  let g := D.grade c.base (footprint t x y)
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (L : Frozen.Selection (Vertex n r (N+1)) ι)
      (σ τ : Equiv.Perm ι) (U : Finset ι),
    L.vertices = footprint t x y ∧ (L.minor t.A).det = 0 ∧
    L.term t.A σ ≠ 0 ∧ L.term t.A τ ≠ 0 ∧ L.Circuit t.A σ τ U ∧
    (∀ i, ReferenceEdge t (t.path x ++ t.path y) (L.row (σ i)) (L.col i)) ∧
    (∃ i ∈ U, L.row (σ i) ∈ t.path x ++ t.path y ∧ L.col i ∈ t.path x ++ t.path y ∧
      L.edge σ i ∉ t.dummy ∧ (L.edge σ i).swap ∉ t.dummy) ∧
    D.Tight (L.edges σ) ∧ D.Tight (L.edges τ) ∧ 2 ≤ U.card ∧
    (∃ d, ∀ i ∈ U, g (L.col i) = d ∧ g (L.row (σ i)) = d) ∧
    (∀ e ∈ L.edges σ ∪ L.edges τ, t.block e.1 ≠ t.block e.2 →
      c.Chronological t j x y e.1 e.2) ∧
    (∀ H ∈ D.cuts, ¬ L.Uniform σ U H →
      ∃ a ∈ U, ∃ b ∈ U, Cross H (L.edge σ a) ∧ Cross H (L.edge τ b) ∧
        L.edge σ a ∉ L.edges τ ∧ L.edge τ b ∉ L.edges σ)

theorem hit_obstruction (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (bad : ¬ Independent A (project s t x y)) :
    Obstruction (setup s (Blocks.active A s) N) t j x y := by
  obtain ⟨ι,fi,de,L,sel,_,cols,test⟩ := hit_minor hs bound hit
  have zero : (L.minor t.A).det = 0 := by
    by_contra nz
    exact bad (test.mp nz).independent
  obtain ⟨σ,term,ref⟩ := hit_reference hs bound hit sel cols
  obtain ⟨τ,U,nz,cycle⟩ := Frozen.Selection.circuit_of_zero term zero
  obtain ⟨st,sc⟩ := hit_chronological hs bound hit sel term
  obtain ⟨tt,tc⟩ := hit_chronological hs bound hit sel nz
  let c := setup s (Blocks.active A s) N
  let g := (c.frozen t j).positivePart.grade c.base (footprint t x y)
  have grade (ρ : Equiv.Perm ι) (p : L.term t.A ρ ≠ 0) :
      ∀ i, g (L.row (ρ i)) = g (L.col i) := by
    obtain ⟨B,m,sing,real,_,_,adm⟩ := hit_support hs bound hit
    unfold g
    rw [← sel]
    exact adm.term_grade (s := 1) (hit_full hs bound hit).2.2.2.1 (sel.trans m.symm)
      sing (by change (B.real.card : ℤ) = 1 * (2*(j:ℤ)+1); omega)
      (outer_data hs bound hit).core.bi p
  obtain ⟨two,one⟩ := cycle.one_grade nz (grade _ term) (grade _ nz)
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  have edge := reference_changes log (outer_data hs bound hit).core.bi ref term nz cycle
  refine ⟨ι,fi,de,L,σ,τ,U,sel,zero,term,nz,cycle,ref,edge,st,tt,two,one,?_,
    fun _ h => cycle.split nz st tt h⟩
  intro e he
  exact (mem_union.mp he).elim (sc e) (tc e)

end UMP.HI.Reverse

namespace UMP.HI.Bulk
open Dictionary Config Cover Layers Reverse
variable {F : Type} [Field F] [DecidableEq F] {n r k : ℕ}
    {s : UMP.Selection n} {A : PairMatrix F r n}

theorem dry.circuit (h : dry A s k) :
    ∃ t j x y, (execute A s (2*n+r) k).1 = .hit t j x y ∧
      4*j+6 ≤ (t.path x).length + (t.path y).length ∧
      ¬ Independent A (project s t x y) ∧
      Obstruction (setup s (Blocks.active A s) (2*n+r)) t j x y := by
  obtain ⟨t,j,x,y,hit,len,bad,_⟩ := h.on_path
  exact ⟨t,j,x,y,hit,len,bad,hit_obstruction h.1 (Nat.le_add_right _ _) hit bad⟩

end UMP.HI.Bulk
