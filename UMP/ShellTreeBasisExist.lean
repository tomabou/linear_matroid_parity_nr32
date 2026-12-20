import UMP.ShellTreeBasis

/-!
# A triangular forest presentation exists for every finite high stage

First saturate forced terminal coordinates, beginning at nonterminals and
nonproportional live edges. All remaining live edges are proportional. Grow
a forest on these components, starting a fresh root only when the current
forest has no live frontier. Include dead neighbours as leaves.

The two maximality arguments certify existence. They are not a prescription
to enumerate vertex sets, nor a claim about RAM costs.
-/
namespace UMP.Shell.TreeBasis

open UMP.Restore UMP.Shell.Beta

variable {K I X : Type} [Field K] {G : I → I → Prop} {a : I → X → K}
    {t : I → Bool} {es : List (I × I)} {l : List (Pick I X)}
    {q u : I → Prop} {i j : I}

theorem Build.fixed (h : Build a t es l q) (hi : t i = false) : q i := by
  induction h with
  | start => exact hi
  | pass _ _ _ ih => exact ih
  | branch _ _ _ _ _ _ ih => exact Or.inl ih
  | seed _ _ _ _ _ _ _ _ ih => exact Or.inl ih

theorem Build.terminal (h : Build a t es l q) (hi : ¬q i) : t i = true :=
  Bool.eq_true_of_not_eq_false (fun e => hi (h.fixed e))

def Pinned (G : I → I → Prop) (a : I → X → K) (t : I → Bool) (q : I → Prop) :=
  ∃ es l, Build a t es l q ∧ (∀ p ∈ l, G p.src p.dst) ∧
    ∀ p ∈ l, q p.src ∧ q p.dst

theorem fresh_outside (used : ∀ p ∈ l, q p.src ∧ q p.dst) (hi : ¬q i) : Fresh l i :=
  fun p hp => ⟨fun e => hi (e ▸ (used p hp).1),fun e => hi (e ▸ (used p hp).2)⟩

/-- In a saturated pinned part even *dead* neighbours of a live pinned
parent are pinned. Thus dead edges need not be visited more than once. -/
theorem closed (h : Maximal (Pinned G a t) q) (e : G i j) (hi : Live a i) (qi : q i) :
    q j := by
  by_contra qj
  obtain ⟨es,l,b,actual,used⟩ := h.1
  obtain ⟨x,hx⟩ := hi
  have more : Pinned G a t (fun k => q k ∨ k = j ∧ q i) := by
    refine ⟨_,_,b.branch (fun eq => qj (eq ▸ qi)) (fresh_outside used qj)
      (b.terminal qj) hx (Or.inl qi),?_,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact e
      · exact actual p hp
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨Or.inl qi,Or.inr ⟨rfl,qi⟩⟩
      · exact ⟨Or.inl (used p hp).1,Or.inl (used p hp).2⟩
  exact qj (h.2 more (fun _ => Or.inl) j (Or.inr ⟨rfl,qi⟩))

/-- Without a pinned endpoint every edge passing the pivot test is
proportional. A failing test would be an admissible two-coordinate seed. -/
theorem proportional (h : Maximal (Pinned G a t) q) (e : G i j)
    (qi : ¬q i) (qj : ¬q j) {y : X} (hy : a i y ≠ 0) :
    ∀ x, minor (a i) (a j) y x = 0 := by
  rcases test_or_seed (j := j) hy with done|⟨x,hx,det⟩
  · exact done
  have ne : i ≠ j := by
    rintro rfl
    exact det (by simp [minor,mul_comm])
  obtain ⟨es,l,b,actual,used⟩ := h.1
  have more : Pinned G a t (fun k => q k ∨ k = i ∨ k = j) := by
    refine ⟨_,_,b.seed ne (fresh_outside used qi) (fresh_outside used qj)
      (b.terminal qi) (b.terminal qj) hx det,?_,?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl|rfl|hp
      · exact e
      · exact e
      · exact actual p hp
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl|rfl|hp
      · exact ⟨Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩
      · exact ⟨Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩
      · exact ⟨Or.inl (used p hp).1,Or.inl (used p hp).2⟩
  exact (qi (h.2 more (fun _ => Or.inl) i (Or.inr (Or.inl rfl)))).elim

/-- A partial forest on the remaining vertices. The colour-extension
invariant prevents splitting a connected component by starting two roots. -/
def Visited (G : I → I → Prop) (a : I → X → K) (t : I → Bool) (q u : I → Prop) :=
  ∃ es l, Build a t es l q ∧ (∀ p ∈ l, G p.src p.dst) ∧
    (∀ p ∈ l, (q p.src ∨ u p.src) ∧ (q p.dst ∨ u p.dst)) ∧
    (∀ k, u k → ¬q k) ∧
    (∀ k, u k → ¬Live a k → Flag (tree es) a k) ∧
    ∀ c, Keeps (tree es) a c → ∃ d, Keeps G a d ∧ ∀ k, u k → Live a k → d k = c k

theorem Pinned.empty (h : Pinned G a t q) : Visited G a t q (fun _ => False) := by
  obtain ⟨es,l,b,actual,used⟩ := h
  exact ⟨es,l,b,actual,fun p hp => ⟨Or.inl (used p hp).1, Or.inl (used p hp).2⟩,
    by simp,by simp,fun _ _ => ⟨fun _ => False,fun _ _ _ _ _ => rfl,by simp⟩⟩

theorem frontier (h : Maximal (Pinned G a t) q) (v : Maximal (Visited G a t q) u)
    (e : G i j) (ui : u i) (hi : Live a i) (qj : ¬q j) : u j := by
  by_contra uj
  obtain ⟨es,l,b,actual,used,free,flag,extend⟩ := v.1
  have qi := free i ui
  obtain ⟨x,hx⟩ := hi
  have ai : Live a i := ⟨x,hx⟩
  have fresh : Fresh l j := fresh_outside (q := fun k => q k ∨ u k) used
    (fun hj => hj.elim qj uj)
  have step := b.branch (i := i) (j := j) (fun eq => uj (eq ▸ ui)) fresh (b.terminal qj) hx
    (Or.inr (proportional h e qi qj hx))
  have eq : (fun k => q k ∨ k = j ∧ q i) = q := by simp [qi]
  rw [eq] at step
  have sub : ∀ k w, tree es k w → tree ((i,j)::es) k w :=
    fun _ _ he => he.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  have next : Visited G a t q (fun k => u k ∨ k = j) := by
    refine ⟨_,_,step,?_,?_,?_,?_,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact e
      · exact actual p hp
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨Or.inr (Or.inl ui),Or.inr (Or.inr rfl)⟩
      · exact ⟨(used p hp).1.imp_right Or.inl,(used p hp).2.imp_right Or.inl⟩
    · rintro k (hk|rfl)
      · exact free _ hk
      · exact qj
    · rintro k (hk|rfl) dead
      · obtain ⟨w,he,hw⟩ := flag _ hk dead
        exact ⟨w,sub _ _ he,hw⟩
      · exact ⟨i,Or.inr List.mem_cons_self,ai⟩
    · intro c keep
      obtain ⟨d,kd,heq⟩ := extend c (fun k w he => keep k w (sub k w he))
      refine ⟨d,kd,?_⟩
      rintro k (hk|rfl) live
      · exact heq _ hk live
      · exact (kd i _ e ai live).symm.trans
          ((heq i ui ai).trans (keep i _ (Or.inl List.mem_cons_self) ai live))
  exact uj (v.2 next (fun _ => Or.inl) j (Or.inr rfl))

/-- With no available frontier, a new live root can be chosen freely.
A component containing an old root cannot be entered a second time. -/
theorem visited_live (sym : ∀ i j, G i j → G j i)
    (h : Maximal (Pinned G a t) q) (v : Maximal (Visited G a t q) u)
    (hj : Live a j) (qj : ¬q j) : u j := by
  classical
  by_contra uj
  obtain ⟨es,l,b,actual,used,free,flag,extend⟩ := v.1
  have cut : Keeps G a u := by
    intro x y e ax ay
    exact propext ⟨fun ux => frontier h v e ux ax
        (fun qy => free x ux (closed h (sym x y e) ay qy)),
      fun uy => frontier h v (sym x y e) uy ay
        (fun qx => free y uy (closed h e ax qx))⟩
  have next : Visited G a t q (fun k => u k ∨ k = j) := by
    refine ⟨es,l,b,actual,?_,?_,?_,?_⟩
    · exact fun p hp => ⟨(used p hp).1.imp_right Or.inl,(used p hp).2.imp_right Or.inl⟩
    · rintro k (hk|rfl)
      · exact free _ hk
      · exact qj
    · rintro k (hk|rfl) dead
      · exact flag k hk dead
      · exact (dead hj).elim
    · intro c keep
      obtain ⟨d,kd,heq⟩ := extend c keep
      refine ⟨fun k => if u k then d k else c j,?_,?_⟩
      · intro x y e ax ay
        simp only [cut x y e ax ay,kd x y e ax ay]
      · rintro k (hk|rfl) live
        · exact (ite_eq_left hk).trans (heq _ hk live)
        · exact ite_eq_right uj
  exact uj (v.2 next (fun _ => Or.inl) j (Or.inr rfl))

/-- The full signed system follows from the selected rows, for every
assignment vanishing at the nonterminals. No forest or traversal is assumed. -/
theorem exists_build [Finite I] (sym : ∀ i j, G i j → G j i)
    (a : I → X → K) (t : I → Bool) :
    ∃ es l q, Build a t es l q ∧ (∀ p ∈ l, G p.src p.dst) ∧
      ∀ z : I → K, (∀ i, t i = false → z i = 0) →
        (∀ p ∈ l, a p.src p.row * z p.dst = a p.dst p.row * z p.src) → Vanishes G a z := by
  classical
  have max (P : (I → Prop) → Prop) (hne : ∃ q, P q) : ∃ q, Maximal P q :=
    (Set.toFinite {q | P q}).exists_maximal hne
  obtain ⟨q,h⟩ := max (Pinned G a t) ⟨_,_,_,.start,by simp,by simp⟩
  obtain ⟨u,v⟩ := max (Visited G a t q) ⟨_,h.1.empty⟩
  obtain ⟨es,l,b,actual,_,_,flag,extend⟩ := v.1
  refine ⟨es,l,q,b,actual,?_⟩
  intro z zero rows
  obtain ⟨pin,edges⟩ := b.equations z zero rows
  have van : Vanishes (tree es) a z := by
    rintro i j (e|e)
    · exact edges i j e
    · exact (edges j i e).symm
  obtain ⟨dead,bal⟩ := (summarize (fun _ _ he => Or.symm he)).mp van
  apply (summarize sym).mpr
  constructor
  · rintro i di ⟨j,e,hj⟩
    by_cases qi : q i
    · exact pin _ qi
    · have qj : ¬q j := fun hh => qi (closed h (sym _ _ e) hj hh)
      exact dead _ di (flag i (frontier h v (sym _ _ e) (visited_live sym h v hj qj) hj qi) di)
  · intro i j hi hj same
    have keep : Keeps G a q := fun x y e ax ay =>
      propext ⟨closed h e ax,closed h (sym _ _ e) ay⟩
    have eq := same q keep
    by_cases qi : q i
    · intro x
      rw [pin i qi,pin j (eq.mp qi),mul_zero,mul_zero]
    · apply bal i j hi hj
      intro c hc
      obtain ⟨d,kd,heq⟩ := extend c hc
      rw [← heq i (visited_live sym h v hi qi) hi,
        ← heq j (visited_live sym h v hj (fun qj => qi (eq.mpr qj))) hj,same d kd]

/-- A finite symmetric graph, possibly already reduced to retained edges,
always has a basis of true one-prefix directions. Every index is kept,
so two rows from one seed edge can refer to the same inner witness. -/
theorem exists_basis [Finite I] [DecidableEq I]
    (sym : ∀ i j, G i j → G j i) (a : I → X → K) (t : I → Bool) :
    ∃ l : List (Pick I X), (∀ p ∈ l, G p.src p.dst) ∧
      LinearIndependent K (out a t l).get ∧
      Submodule.span K (Set.range (out a t l).get) = space G a (axis K t) := by
  obtain ⟨es,l,q,b,actual,complete⟩ := exists_build sym a t
  refine ⟨l,actual,b.independent,?_⟩
  apply Subspace.dualAnnihilator_inj.mp
  ext f
  rw [annihilate,Submodule.mem_dualAnnihilator]
  change Submodule.span K _ ≤ LinearMap.ker f ↔ _
  rw [Submodule.span_le,Relay.get_span]
  constructor
  · intro hf
    exact complete (fun i => f (axis K t i)) (fun i hi => by simp [axis,hi])
      (fun p hp => (eval_ray f p).mp (hf (List.mem_map_of_mem hp)))
  · rintro h w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    exact (eval_ray f p).mpr (h _ _ (actual p hp) p.row)

/-- In particular all true edges are spanned using picks exclusively on
the sparse input. There is no requirement that a given sparse traversal
already be oriented from the correct roots. -/
theorem sparse_basis [Finite I] [DecidableEq I] {T : I → I → Prop}
    (sym : ∀ i j, G i j → G j i) (tsym : ∀ i j, T i j → T j i)
    (sub : ∀ i j, T i j → G i j)
    (connected : ∀ c, Keeps T a c → Keeps G a c)
    (marked : ∀ i, ¬Live a i → Flag G a i → Flag T a i) (t : I → Bool) :
    ∃ l : List (Pick I X), (∀ p ∈ l, T p.src p.dst ∧ G p.src p.dst) ∧
      LinearIndependent K (out a t l).get ∧
      Submodule.span K (Set.range (out a t l).get) = space G a (axis K t) := by
  obtain ⟨l,actual,ind,sp⟩ := exists_basis tsym a t
  exact ⟨l,fun p hp => ⟨actual p hp,sub _ _ (actual p hp)⟩,ind,
    sp.trans (forest_span sym tsym sub connected marked _)⟩

end UMP.Shell.TreeBasis
