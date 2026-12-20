import UMP.HIFragCoherent
import UMP.HITrialSolver

/-!
# Only the vertices on the two actual arms matter for uniqueness

Any alternating circuit against the reference term of the full pivot
minor is contained in the concatenation of the search paths. Otherwise
an oldest omitted tip on the circuit would have to meet a path vertex
or a newer auxiliary vertex. Both possibilities are excluded.

Thus singularity produces two distinct perfect matchings of the
induced path graph, with **no off-path auxiliary vertices**. This is
the direction required for the uniqueness argument of HI 4.31–32.
-/

namespace UMP.HI.Reverse
open Frozen Config Finset
variable {V F ι : Type} [DecidableEq V] [Field F]
    {t : State V F} {P : List V} {base : V → Bool} {O : Set V}
    {B : V → V → F} {ps : List (Pivot V)}
    {L : Frozen.Selection V ι} {σ τ : Equiv.Perm ι} {U : Finset ι}

theorem shielded_circuit [Fintype ι] [DecidableEq ι]
    (log : Log O B t ps) (bi : Bipartite base t.A) (silent : Shields t P)
    (ref : ∀ i, ReferenceEdge t P (L.row (σ i)) (L.col i))
    (nz : L.term t.A σ ≠ 0) (nt : L.term t.A τ ≠ 0) (cycle : L.Circuit t.A σ τ U) :
    ∀ i ∈ U, L.row (σ i) ∈ P ∧ L.col i ∈ P := by
  let D := turned L σ U
  let keep (p : Pivot V) := decide (tip p ∉ P ∧ tip p ∈ D)
  have classify (v : V) (hv : v ∈ D) (out : v ∉ P) :
      ∃ p ∈ ps.filter keep, v = tip p ∨ v = bud p := by
    obtain ⟨i,m,eq⟩ := turned_iff.mp hv
    have row : L.row (σ i) ∈ D := turned_iff.mpr ⟨i,m,.inl rfl⟩
    have col : L.col i ∈ D := turned_iff.mpr ⟨i,m,.inr rfl⟩
    rcases ref i with ⟨a,b,_⟩|⟨r,c,dummy⟩
    · exact (out (eq.elim (fun h => h.symm ▸ a) (fun h => h.symm ▸ b))).elim
    rw [log.stored] at dummy
    rcases dummy with a|a
    · obtain ⟨p,mp,he⟩ := mem_pairs.mp a
      rw [names_pair,Prod.mk.injEq] at he
      exact ⟨p,List.mem_filter.mpr ⟨mp,decide_eq_true (by rw [he.1]; exact ⟨r,row⟩)⟩,by rw [he.1,he.2]; exact eq⟩
    · obtain ⟨p,mp,he⟩ := mem_pairs.mp a
      rw [names_pair,Prod.mk.injEq] at he
      exact ⟨p,List.mem_filter.mpr ⟨mp,decide_eq_true (by rw [he.1]; exact ⟨c,col⟩)⟩,
        by rw [he.1,he.2]; exact eq.symm⟩
  have inside (v : V) (hv : v ∈ D) : v ∈ P := by
    by_contra out
    obtain ⟨q,mq,_⟩ := classify v hv out
    have rev := log.built.reverse.filtered keep
    obtain ⟨p,mp,avoid⟩ := last_tip (List.ne_nil_of_mem mq) rev
    obtain ⟨old,flag⟩ := List.mem_filter.mp mp
    have pair : (tip p,bud p) ∈ t.dummy :=
      log.stored.symm ▸ mem_pairs.mpr ⟨_,old,names_pair _⟩
    have ok : tip p ∉ P ∧ tip p ∈ D := of_decide_eq_true flag
    obtain ⟨z,mz,ne,adj⟩ := turned_other nz nt cycle _ ok.2 (bud p)
    have outside : z ∉ P := fun mz' => ok.1 (silent _ pair z mz' adj)
    obtain ⟨r,mr,which⟩ := classify z mz outside
    rcases avoid _ mr with rfl|d
    · exact bi.flip adj (congrArg base ((which.resolve_right ne).symm))
    have clash := avoids_endpoints bi (diagonal_of_reverse rev mr) (diagonal_of_reverse rev mp) d
    rcases which with rfl|rfl
    · exact clash.1 adj
    · exact clash.2 adj
  exact fun i mi => ⟨inside _ (turned_iff.mpr ⟨i,mi,.inl rfl⟩),
    inside _ (turned_iff.mpr ⟨i,mi,.inr rfl⟩)⟩

def PathMatching (t : State V F) (P : List V) (M : Finset (V × V)) :=
  Frozen.Matches P.toFinset M ∧ ∀ e ∈ M, t.A e.1 e.2 ≠ 0 ∧ e.1 ∈ P ∧ e.2 ∈ P

theorem restrict_matching [Fintype ι] [DecidableEq ι] (incl : P.toFinset ⊆ L.vertices)
    (nz : L.term t.A σ ≠ 0) (both : ∀ i, L.row (σ i) ∈ P ↔ L.col i ∈ P) :
    PathMatching t P ((L.edges σ).filter fun e => e.2 ∈ P) := by
  have paired (e) (he : e ∈ L.edges σ) : e.1 ∈ P ↔ e.2 ∈ P := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact both i
  constructor
  · intro z
    rw [degree,sum_filter]
    by_cases m : z ∈ P
    · have full := L.matches_vertices σ z
      rw [hit,ite_eq_left (incl (List.mem_toFinset.mpr m))] at full
      rw [hit,ite_eq_left (List.mem_toFinset.mpr m)]
      refine Eq.trans ?_ full
      rw [degree]
      apply sum_congr rfl
      intro e he
      split
      · rfl
      · next no =>
        have n : z ≠ e.2 := fun h => no (h ▸ m)
        have l : z ≠ e.1 := fun h => no ((paired e he).mp (h ▸ m))
        simp [n,l]
    · simp only [hit,List.mem_toFinset,m,ite_false]
      apply sum_eq_zero
      intro e he
      split
      · next l =>
        have n : z ≠ e.2 := fun h => m (h.symm ▸ l)
        have h : z ≠ e.1 := fun h => m (h.symm ▸ (paired e he).mpr l)
        simp [n,h]
      · rfl
  · intro e m
    obtain ⟨h,l⟩ := mem_filter.mp m
    exact ⟨L.term_nonzero nz h,(paired e h).mpr l,l⟩

theorem circuit_matchings [Fintype ι] [DecidableEq ι]
    (incl : P.toFinset ⊆ L.vertices)
    (ref : ∀ i, ReferenceEdge t P (L.row (σ i)) (L.col i))
    (nz : L.term t.A σ ≠ 0) (nt : L.term t.A τ ≠ 0) (cycle : L.Circuit t.A σ τ U)
    (inside : ∀ i ∈ U, L.row (σ i) ∈ P ∧ L.col i ∈ P) :
    ∃ M N, PathMatching t P M ∧ PathMatching t P N ∧ M ≠ N := by
  have both (i) : L.row (σ i) ∈ P ↔ L.col i ∈ P := by
    rcases ref i with ⟨a,b,_⟩|⟨a,b,_⟩ <;> simp [a,b]
  have alt (i) : L.row (τ i) ∈ P ↔ L.col i ∈ P := by
    by_cases m : i ∈ U
    · obtain ⟨j,mj,eq⟩ := cycle.inside _ m
      rw [eq]
      exact iff_of_true (inside j mj).1 (inside i m).2
    rw [cycle.fixed _ m]
    exact both i
  refine ⟨_,_,restrict_matching incl nz both,restrict_matching incl nt alt,?_⟩
  intro eq
  obtain ⟨i,m⟩ := cycle.nonempty
  have a : L.edge σ i ∈ (L.edges σ).filter (fun e => e.2 ∈ P) :=
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),(inside i m).2⟩
  rw [eq] at a
  obtain ⟨j,_,h⟩ := mem_image.mp (mem_filter.mp a).1
  have ji := L.col_injective (show L.col j = L.col i from congrArg Prod.snd h)
  subst j
  exact cycle.moves _ m (L.row_injective (congrArg Prod.fst h))

end UMP.HI.Reverse


namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset Frozen Augment
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_shields (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    Shields t (t.path x ++ t.path y) := by
  obtain ⟨ctx,lx,ly,_⟩ := hit_data hs bound hit
  obtain ⟨_,tr⟩ := ctx.1.2.2.2
  have p := Shielded.trace (setup_bank bound) tr
  exact (p _ lx).append (p _ ly)

theorem hit_two_matchings (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (bad : ¬ Completed A (project s t x y) (Blocks.active A s \ spent (t.path x ++ t.path y))) :
    let P := t.path x ++ t.path y
    ∃ M N, PathMatching t P M ∧ PathMatching t P N ∧ M ≠ N := by
  intro P
  obtain ⟨ι,fi,de,L,sel,_,cols,test⟩ := hit_minor hs bound hit
  have zero : (L.minor t.A).det = 0 := not_not.mp (mt test.mp bad)
  obtain ⟨σ,nz,ref⟩ := hit_reference hs bound hit sel cols
  obtain ⟨τ,U,nt,cycle⟩ := Frozen.Selection.circuit_of_zero nz zero
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  have inside := shielded_circuit log (outer_data hs bound hit).core.bi
    (hit_shields hs bound hit) ref nz nt cycle
  apply circuit_matchings _ ref nz nt cycle inside
  rw [sel]
  exact fun _ m => (mem_footprint _).mpr (.inl (List.mem_toFinset.mp m))

theorem hit_unique_completed (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (unique : ∃! M, PathMatching t (t.path x ++ t.path y) M) :
    Completed A (project s t x y) (Blocks.active A s \ spent (t.path x ++ t.path y)) := by
  by_contra bad
  obtain ⟨_,_,a,b,ne⟩ := hit_two_matchings hs bound hit bad
  exact ne (unique.unique a b)

theorem hit_unique_shortest (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (unique : ∃! M, PathMatching t (t.path x ++ t.path y) M) :
    Shortest A s (project s t x y) :=
  hit_shortest hs bound hit ((hit_check hs bound hit).trans
    (rankTest_iff.mpr (hit_unique_completed hs bound hit unique).independent))

end UMP.HI.Reverse

namespace UMP.HI.Bulk
open Dictionary Config Cover Layers Reverse
variable {F : Type} [Field F] [DecidableEq F] {n r k : ℕ}
    {s : UMP.Selection n} {A : PairMatrix F r n}

theorem dry.two_matchings (h : dry A s k) :
    ∃ t j x y, (execute A s (2*n+r) k).1 = .hit t j x y ∧
      ∃ M N, PathMatching t (t.path x ++ t.path y) M ∧
        PathMatching t (t.path x ++ t.path y) N ∧ M ≠ N := by
  obtain ⟨t,j,x,y,hit,_,bad,_⟩ := h.on_path
  exact ⟨t,j,x,y,hit,hit_two_matchings h.1 (Nat.le_add_right _ _) hit
    (fun ok => bad ok.independent)⟩

end UMP.HI.Bulk

namespace UMP.HI.Trial
open Reverse
variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ} {A : PairMatrix F r n}

theorem failure_two_matchings (h : solve A = none) :
    ∃ t j x y, (execute A (run A).last (2*n+r) (r/2)).1 = .hit t j x y ∧
      ∃ M N, PathMatching t (t.path x ++ t.path y) M ∧
        PathMatching t (t.path x ++ t.path y) N ∧ M ≠ N :=
  (failure h).two_matchings

end UMP.HI.Trial
