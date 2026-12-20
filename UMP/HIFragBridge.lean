import UMP.HIFragMatch

/-!
# The odd-bridge induction of HI 4.29

The split can be highly asymmetric: one half may consist of a separator
and the entire already assembled remainder. No uniqueness assumption
is made on either full half. Recursion is on the two halves after
deleting the endpoints of the forced bridge.
-/

namespace UMP.HI.Reverse
open Finset Frozen
variable {V F : Type} [DecidableEq V] [Field F] {t : State V F}
    {X Y U : Finset V} {M N : Finset (V × V)} {e f : V × V} {x y : V}

def OnSupport (t : State V F) (U : Finset V) (M : Finset (V × V)) :=
  Matches U M ∧ ∀ e ∈ M, t.A e.1 e.2 ≠ 0 ∧ e.1 ∈ U ∧ e.2 ∈ U

def Rigid (t : State V F) (U : Finset V) :=
  ∀ ⦃M N⦄, OnSupport t U M → OnSupport t U N → M = N

theorem Rigid.empty (t : State V F) : Rigid t ∅ := by
  intro M N a b
  ext e
  exact iff_of_false (fun m => notMem_empty _ (a.2 e m).2.1)
    (fun m => notMem_empty _ (b.2 e m).2.1)

theorem OnSupport.restrict (h : OnSupport t U M) (sub : X ⊆ U)
    (same : ∀ e ∈ M, e.1 ∈ X ↔ e.2 ∈ X) :
    OnSupport t X (M.filter fun e => e.1 ∈ X) := by
  constructor
  · intro z
    rw [degree,sum_filter]
    by_cases m : z ∈ X
    · have full := h.1 z
      rw [hit,ite_eq_left (sub m)] at full
      rw [hit,ite_eq_left m]
      refine Eq.trans ?_ full
      rw [degree]
      apply sum_congr rfl
      intro a ma
      split
      · rfl
      · next no =>
        have n : z ≠ a.1 := fun e => no (e ▸ m)
        have l : z ≠ a.2 := fun e => no ((same _ ma).mpr (e ▸ m))
        simp [n,l]
    · rw [hit,ite_eq_right m]
      apply sum_eq_zero
      intro a ma
      split
      · next l =>
        have n : z ≠ a.1 := fun e => m (e.symm ▸ l)
        have p : z ≠ a.2 := fun e => m (e.symm ▸ (same _ ma).mp l)
        simp [n,p]
      · rfl
  · intro a m
    obtain ⟨ma,l⟩ := mem_filter.mp m
    exact ⟨(h.2 a ma).1,l,(same a ma).mp l⟩

theorem OnSupport.force [Fintype V] (h : OnSupport t U M) (sub : X ⊆ U)
    (odd : Odd X.card)
    (bridge : ∀ f, t.A f.1 f.2 ≠ 0 → f.1 ∈ U → f.2 ∈ U → Cross X f → f = e) :
    e ∈ M := by
  by_contra no
  have quiet : boundary X M = 0 := boundary_zero fun f m cut =>
    no (bridge _ (h.2 _ m).1 (h.2 _ m).2.1 (h.2 _ m).2.2 cut ▸ m)
  have count : endpointSum M (hit X) = (X.card : ℤ) := by
    rw [← sum_degree]
    rw [show degree M = hit U from funext h.1]
    rw [sum_hit]
    have a : U.filter (· ∈ X) = X := by
      ext z
      exact mem_filter.trans ⟨fun g => g.2,fun m => ⟨sub m,m⟩⟩
    simp only [hit,← sum_filter,a,sum_const,nsmul_eq_mul,mul_one]
  rw [endpoint_cut,quiet] at count
  obtain ⟨k,hk⟩ := odd
  omega

theorem OnSupport.exclusive (h : OnSupport t U M) (m : e ∈ M) (n : f ∈ M)
    (ne : f ≠ e) (left : x = e.1 ∨ x = e.2) : x ≠ f.1 ∧ x ≠ f.2 := by
  let w (p : V × V) : ℤ := (if x = p.1 then 1 else 0) + (if x = p.2 then 1 else 0)
  have pos (p : V × V) : 0 ≤ w p := by unfold w; split_ifs <;> decide
  have a : w f ≤ ∑ p ∈ M.erase e, w p :=
    single_le_sum (fun p _ => pos p) (mem_erase.mpr ⟨ne,n⟩)
  have count : w e + ∑ p ∈ M.erase e, w p = hit U x :=
    (add_sum_erase M w m).trans (h.1 x)
  unfold hit w at count a
  rcases left with eq|eq <;> simp only [eq,ite_true] at * <;> split_ifs at count a <;>
    first | omega | constructor <;> assumption


theorem OnSupport.split_bridge (h : OnSupport t (X ∪ Y) M) (d : Disjoint X Y)
    (hx : x ∈ X) (hy : y ∈ Y) (orient : e = (x,y) ∨ e = (y,x)) (me : e ∈ M)
    (bridge : ∀ f, t.A f.1 f.2 ≠ 0 → f.1 ∈ X ∪ Y → f.2 ∈ X ∪ Y → Cross X f → f = e) :
    OnSupport t (X.erase x) (M.filter fun f => f.1 ∈ X.erase x) ∧
    OnSupport t (Y.erase y) (M.filter fun f => f.1 ∈ Y.erase y) ∧
    M = insert e ((M.filter fun f => f.1 ∈ X.erase x) ∪
      (M.filter fun f => f.1 ∈ Y.erase y)) := by
  have xy := disjoint_left.mp d hx
  have yx := disjoint_right.mp d hy
  have parts (f) (m : f ∈ M) :
      (f.1 ∈ X.erase x ↔ f.2 ∈ X.erase x) ∧
      (f.1 ∈ Y.erase y ↔ f.2 ∈ Y.erase y) ∧
      (f = e ∨ f.1 ∈ X.erase x ∨ f.1 ∈ Y.erase y) := by
    by_cases n : f = e
    · subst f
      rcases orient with rfl|rfl <;> simp [xy,yx]
    have ex := h.exclusive me m n (x := x) (by rcases orient with rfl|rfl <;> simp)
    have ey := h.exclusive me m n (x := y) (by rcases orient with rfl|rfl <;> simp)
    obtain ⟨a,u,v⟩ := h.2 _ m
    have same : f.1 ∈ X ↔ f.2 ∈ X := by
      by_contra no
      exact n (bridge _ a u v no)
    simp only [mem_erase,ex.1.symm,ex.2.symm,ey.1.symm,ey.2.symm,ne_eq,
      not_false_eq_true,true_and,n,false_or]
    refine ⟨same,?_,mem_union.mp u⟩
    constructor
    · intro l
      exact (mem_union.mp v).resolve_left (fun r => disjoint_left.mp d (same.mpr r) l)
    · intro r
      exact (mem_union.mp u).resolve_left (fun l => disjoint_left.mp d (same.mp l) r)
  refine ⟨h.restrict ((erase_subset x X).trans subset_union_left) (fun _ m => (parts _ m).1),
    h.restrict ((erase_subset y Y).trans subset_union_right) (fun _ m => (parts _ m).2.1),?_⟩
  ext f
  rw [mem_insert,mem_union,mem_filter,mem_filter]
  constructor
  · intro mf
    have := (parts _ mf).2.2
    tauto
  · rintro (rfl|⟨m,_⟩|⟨m,_⟩) <;> assumption

theorem Rigid.bridge [Fintype V] (d : Disjoint X Y) (hx : x ∈ X) (hy : y ∈ Y)
    (odd : Odd X.card) (orient : e = (x,y) ∨ e = (y,x))
    (bridge : ∀ f, t.A f.1 f.2 ≠ 0 → f.1 ∈ X ∪ Y → f.2 ∈ X ∪ Y → Cross X f → f = e)
    (left : Rigid t (X.erase x)) (right : Rigid t (Y.erase y)) :
    Rigid t (X ∪ Y) := by
  intro M N a b
  obtain ⟨l,r,m⟩ := a.split_bridge d hx hy orient (a.force subset_union_left odd bridge) bridge
  obtain ⟨u,v,n⟩ := b.split_bridge d hx hy orient (b.force subset_union_left odd bridge) bridge
  exact m.trans ((congrArg (insert e) (congrArg₂ (· ∪ ·) (left l u) (right r v))).trans n.symm)


theorem Rigid.link [Fintype V] {base : V → Bool} (bi : Bipartite base t.A)
    (d : Disjoint X Y) (hx : x ∈ X) (hy : y ∈ Y) (odd : Odd X.card)
    (only : ∀ u ∈ X, ∀ v ∈ Y, Adj t.A u v → u = x ∧ v = y)
    (left : Rigid t (X.erase x)) (right : Rigid t (Y.erase y)) :
    Rigid t (X ∪ Y) := by
  let e := if base x then (x,y) else (y,x)
  refine Rigid.bridge d hx hy odd (e := e) (by unfold e; split <;> simp) ?_ left right
  rintro ⟨u,v⟩ edge mu mv cross
  obtain ⟨r,c⟩ := bi u v edge
  by_cases h : u ∈ X
  · have out : v ∉ X := fun g => cross (iff_of_true h g)
    obtain ⟨rfl,rfl⟩ := only u h v ((mem_union.mp mv).resolve_left out) (.inl edge)
    simp [e,r]
  · have inX : v ∈ X := by
      by_contra no
      exact cross (iff_of_false h no)
    obtain ⟨rfl,rfl⟩ := only v inX u ((mem_union.mp mu).resolve_left h) (.inr edge)
    simp [e,c]

/-- One induction step of 4.29 / 4.30 on the fragments stored by the search.
All contacts between the separator and the assembled remainder are allowed. -/
theorem Rigid.attach_frag [Fintype V] {base : V → Bool} (bi : Bipartite base t.A)
    (hx : x ∈ t.frag x) (hy : y ∉ U)
    (d : Disjoint (t.frag x).toFinset (insert y U)) (odd : Odd (t.frag x).toFinset.card)
    (separator : ∀ u ∈ t.frag x, Adj t.A u y → u = x)
    (away : ∀ u ∈ t.frag x, ∀ v ∈ U, ¬ Adj t.A u v)
    (fragment : Rigid t ((t.frag x).toFinset.erase x)) (rest : Rigid t U) :
    Rigid t ((t.frag x).toFinset ∪ insert y U) := by
  refine Rigid.link bi d (List.mem_toFinset.mpr hx) (mem_insert_self _ _) odd ?_ fragment
    (by simpa [hy] using rest)
  intro u hu v hv adj
  rcases mem_insert.mp hv with rfl|m
  · exact ⟨separator _ (List.mem_toFinset.mp hu) adj,rfl⟩
  · exact (away _ (List.mem_toFinset.mp hu) _ m adj).elim

theorem Rigid.path {P : List V} (rigid : Rigid t P.toFinset)
    (a : PathMatching t P M) (b : PathMatching t P N) : M = N := by
  apply rigid
  · simpa only [PathMatching,OnSupport,List.mem_toFinset] using a
  · simpa only [PathMatching,OnSupport,List.mem_toFinset] using b

open Dictionary Config Cover Layers Augment
variable [DecidableEq F] {n r cap j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {u : State (Vertex n r (cap+1)) F} {v w : Vertex n r (cap+1)}

theorem hit_rigid_completed (hs : Independent A s) (bound : 2*n ≤ cap)
    (hit : (execute A s cap k).1 = .hit u j v w)
    (rigid : Rigid u (u.path v ++ u.path w).toFinset) :
    Completed A (project s u v w) (Blocks.active A s \ spent (u.path v ++ u.path w)) := by
  by_contra bad
  obtain ⟨_,_,a,b,ne⟩ := hit_two_matchings hs bound hit bad
  exact ne (rigid.path a b)

end UMP.HI.Reverse
