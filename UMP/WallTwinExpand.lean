import UMP.WallTwinIndex

/-!
# The sparse graph on the original physical rows

The retained graph has at least one live neighbour at every representative
that needs one. Attach each additional copy to just that one neighbour.
Isolated copies do not become connected to an isolated representative.
-/
namespace UMP.Shell.TreeTransfer.Twins
open TreeBasis Beta
variable {P Q C X F : Type} [Field F]
    {a : Q → X → F} {H G : Q → Q → Prop} {l : List (Edge C Q)}
    {active : Q → Bool} {g : Groups P Q} {extra : List P}

/-- For live vertices, forbidding a new singleton component is obtained by
testing the singleton coloring. An isolated vertex with a loop is excluded. -/
theorem incident (m : Preserves a H G) (symm : ∀ i j, H i j → H j i)
    (irr : ∀ i, ¬ G i i) {i : Q} (marked : Flag G a i) :
    Flag H a i := by
  by_cases hi : Live a i
  · obtain ⟨j,e,lj⟩ := marked
    by_contra miss
    have singleton : Keeps H a (fun x => x = i) := by
      intro x y h lx ly
      apply propext
      constructor
      · rintro rfl
        exact (miss ⟨_,h,ly⟩).elim
      · rintro rfl
        exact (miss ⟨_,symm _ _ h,lx⟩).elim
    have ji : j = i := (m.connected _ singleton i j e hi lj).mp rfl
    exact irr i (ji ▸ e)
  · exact m.marked i hi marked

variable [DecidableEq Q]

theorem expand_small (active : Q → Bool) (extra : List P) (l : List (Edge C Q)) :
    ∀ p q, tree (pairs (expand g active extra l)) p q →
      tree (pairs l) (g.key p) (g.key q) := by
  have direct (p q : P) (m : (p,q) ∈ pairs (expand g active extra l)) :
      tree (pairs l) (g.key p) (g.key q) := by
    obtain ⟨e,me,h⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rcases List.mem_append.mp me with first|second
    · obtain ⟨v,mem,rfl⟩ := List.mem_map.mp first
      simp only [move,g.exactKey _]
      exact oriented_iff.mpr ⟨v,List.mem_append_left _ mem,rfl,rfl⟩
    · obtain ⟨u,_,hit⟩ := List.mem_filterMap.mp second
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨mz,src,_⟩ := sound hz
      exact oriented_iff.mpr ⟨z,mz,src,(g.exactKey z.j).symm⟩
  rintro p q (m|m)
  · exact direct p q m
  · exact Or.symm (direct q p m)

theorem expand_rep (active : Q → Bool) (extra : List P) (i j : Q)
    (m : tree (pairs l) i j) :
    tree (pairs (expand g active extra l)) (g.rep i) (g.rep j) := by
  have direct (x y : Q) (h : (x,y) ∈ pairs l) :
      (g.rep x,g.rep y) ∈ pairs (expand g active extra l) := by
    obtain ⟨u,hu,p⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
    exact List.mem_map.mpr ⟨move g.rep u,List.mem_append_left _ (List.mem_map_of_mem hu),rfl⟩
  exact m.imp (direct i j) (direct j i)

theorem expand_link (cov : ∀ u, u ≠ g.rep (g.key u) → u ∈ extra)
    (live : ∀ q, active q = true ↔ Live a q)
    {u : P} (flag : Flag (tree (pairs l)) a (g.key u)) :
    ∃ q, Live a q ∧ tree (pairs l) (g.key u) q ∧
      tree (pairs (expand g active extra l)) u (g.rep q) := by
  obtain ⟨q,edge,hq⟩ := flag
  by_cases equal : u = g.rep (g.key u)
  · exact ⟨q,hq,edge,by rw [equal]; exact expand_rep active extra _ _ edge⟩
  obtain ⟨e,m,src,dst⟩ := oriented_iff.mp edge
  obtain ⟨z,hz⟩ := filled m ((live e.j).mpr (dst.symm ▸ hq))
  rw [src] at hz
  obtain ⟨mz,s,d⟩ := sound hz
  refine ⟨z.j,(live _).mp d,oriented_iff.mpr ⟨z,mz,s,rfl⟩,Or.inl ?_⟩
  apply List.mem_map.mpr
  refine ⟨spokeAt g.rep u z, List.mem_append_right _ ?_,rfl⟩
  exact List.mem_filterMap.mpr ⟨u,cov u equal,by rw [hz];rfl⟩

theorem expand_preserves {Y : Type} {b : P → Y → F}
    (cov : ∀ u, u ≠ g.rep (g.key u) → u ∈ extra)
    (live : ∀ q, active q = true ↔ Live a q)
    (align : ∀ u, Live b u ↔ Live a (g.key u))
    (small : Preserves a (tree (pairs l)) G) (symm : ∀ i j, G i j → G j i)
    (irr : ∀ i, ¬G i i) :
    Preserves b (tree (pairs (expand g active extra l))) (fun u v => G (g.key u) (g.key v)) := by
  have same (q : Q) : Live b (g.rep q) ↔ Live a q := by
    rw [align,g.exactKey]
  have link {u : P} (flag : Flag G a (g.key u)) :=
    expand_link cov live (incident small (fun _ _ e => Or.symm e) irr flag)
  refine ⟨fun i j h => small.sub _ _ (expand_small active extra l _ _ h),?_,?_⟩
  · intro color kept
    have proj : Keeps (tree (pairs l)) a (color ∘ g.rep) := by
      intro i j edge li lj
      exact kept _ _ (expand_rep active extra i j edge) ((same i).mpr li) ((same j).mpr lj)
    have agree (u : P) (lu : Live b u) (flag : Flag G a (g.key u)) :
        color u = color (g.rep (g.key u)) := by
      obtain ⟨q,lq,edge,copy⟩ := link flag
      exact (kept u _ copy lu ((same q).mpr lq)).trans
        (proj _ _ edge ((align u).mp lu) lq).symm
    intro i j edge li lj
    have x := (align i).mp li
    have y := (align j).mp lj
    exact (agree i li ⟨_,edge,y⟩).trans ((small.connected _ proj _ _ edge x y).trans
      (agree j lj ⟨_,symm _ _ edge,x⟩).symm)
  · rintro i _ ⟨j,edge,livej⟩
    obtain ⟨q,lq,_,copy⟩ := link (u := i) ⟨_,edge,(align j).mp livej⟩
    exact ⟨_,copy,(same q).mpr lq⟩

end UMP.Shell.TreeTransfer.Twins
