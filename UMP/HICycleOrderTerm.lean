import UMP.HICycleOrderArm

/-! # Reference terms retaining the precise position of every arm edge -/

namespace UMP.HI.Reverse
open Config
variable {V F : Type} [DecidableEq V] [Field F] {t : State V F} {x y u v : V}

def Routed (t : State V F) (x y u v : V) :=
  ReferenceEdge t (t.path x ++ t.path y) u v ∧
  (u ∈ t.path x ++ t.path y → ArmEdge t x y u v)

noncomputable def routedTable (t : State V F) (x y u v : V) : F := by
  classical
  exact if Routed t x y u v then t.A u v else 0

omit [DecidableEq V] in
theorem routed_iff : routedTable t x y u v ≠ 0 ↔ t.A u v ≠ 0 ∧ Routed t x y u v := by
  classical
  unfold routedTable
  split <;> simp_all

private theorem castAdj (h : Adj (skipDiagonal t) u v) :
    Adj t.A u v ∧ (u,v) ∉ t.dummy ∧ (v,u) ∉ t.dummy := by
  by_cases a : (u,v) ∈ t.dummy
  · simp [Adj,skipDiagonal,a] at h
  by_cases b : (v,u) ∈ t.dummy
  · simp [Adj,skipDiagonal,b] at h
  exact ⟨by simpa [Adj,skipDiagonal,a,b] using h,a,b⟩

private theorem liftAdj (m : u ∈ t.path x ++ t.path y) (n : v ∈ t.path x ++ t.path y)
    (a : ArmEdge t x y u v) (h : Adj (skipDiagonal t) u v) :
    Adj (routedTable t x y) u v := by
  obtain ⟨e,l,r⟩ := castAdj h
  exact e.imp (fun z => routed_iff.mpr ⟨z,.inl ⟨m,n,l,r⟩,fun _ => a⟩)
    (fun z => routed_iff.mpr ⟨z,.inl ⟨n,m,r,l⟩,fun _ => a.symm⟩)

variable [Fintype V] [DecidableEq F] {c : Config V} {k : ℕ} {z : V}

private theorem route_arm (a : c.OuterHit t k x y) (w : Wired t) (q : Untied t)
    (l : t.labeled z = true) (side : z = x ∨ z = y) :
    OpenRoute (routedTable t x y) (t.path z) z := by
  obtain ⟨d,eq,m⟩ := w _ l
  obtain ⟨b,eb,g⟩ := q _ l
  have be : b = d := List.append_cancel_right (eb.symm.trans eq)
  subst b
  refine ⟨d,eq,(m.combine g).at_pairs ?_⟩
  intro u v p r e h i
  have sub (u) (mu : u ∈ d) : u ∈ t.path x ++ t.path y := by
    have mem : u ∈ t.path z := eq.symm ▸ List.mem_append_left _ mu
    exact List.mem_append.mpr (side.elim (fun f => .inl (f ▸ mem)) (fun f => .inr (f ▸ mem)))
  have he : Coupled t.A p := h.mono fun _ _ _ _ edge => (castAdj edge).1
  exact liftAdj (sub u (by simp [e])) (sub v (by simp [e]))
    (a.armEdge w side (q := r ++ [z]) he (by simp [eq,e])) i

end UMP.HI.Reverse

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset Frozen
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem routed_cover (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    HasCover (routedTable t x y) (t.path x ++ t.path y).toFinset := by
  have nd := (hit_paths hs bound hit).1
  have full : (t.path x ++ (t.path y).reverse).Nodup := by
    obtain ⟨a,b,d⟩ := List.nodup_append.mp nd
    exact List.nodup_append.mpr ⟨a,by simpa using b,
      fun i hi l hl => d i hi l (List.mem_reverse.mp hl)⟩
  obtain ⟨_,tr⟩ := (hit_data hs bound hit).1.1.2.2.2
  have w := Wired.trace (setup_bank bound) tr
  obtain ⟨q,u⟩ := Untied.trace (setup_bank bound) tr
  have a := outer_data hs bound hit
  have m := route_arm a w q a.lx (.inl rfl)
  have b := route_arm a w q a.ly (.inr rfl)
  have mx := a.forest.walks.last a.lx
  have my := a.forest.walks.last a.ly
  have diff := a.separate mx my
  have ed : Adj (skipDiagonal t) x y := by
    have h : (x,y) ∉ t.dummy := fun h => diff (u _ h).1
    have g : (y,x) ∉ t.dummy := fun h => diff.symm (u _ h).1
    simpa [Adj,skipDiagonal,h,g] using a.edge
  have e := liftAdj (List.mem_append_left _ mx) (List.mem_append_right _ my)
    (.inl (.inl ⟨rfl,rfl⟩)) ed
  simpa using path_cover (m.close b e) full

theorem hit_routed (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : Frozen.Selection (Vertex n r (N+1)) ι} (sel : L.vertices = footprint t x y)
    (cols : ∀ i, (setup s (Blocks.active A s) N).base (L.col i) = false) :
    ∃ σ, L.term t.A σ ≠ 0 ∧
      ∀ i, Routed t x y (L.row (σ i)) (L.col i) := by
  classical
  let P := t.path x ++ t.path y
  let B := routedTable t x y
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  have d := outer_data hs bound hit
  have initial : HasCover B P.toFinset := routed_cover hs bound hit
  let keep (p : Pivot (Vertex n r (N+1))) := decide (tip p ∉ P)
  have unit (p) (m : p ∈ ps) : (tip p,bud p) ∈ t.dummy :=
    log.stored.symm ▸ mem_pairs.mpr ⟨_,m,names_pair _⟩
  have both (p) (m : p ∈ ps) : tip p ∈ P ↔ bud p ∈ P := by
    simp only [P,List.mem_append]
    exact or_congr (hit_dummy_path hs bound hit d.lx (unit _ m)).2
      (hit_dummy_path hs bound hit d.ly (unit _ m)).2
  have diag (p) (h : p ∈ ps.filter keep) : B p.row p.col ≠ 0 := by
    obtain ⟨m,v⟩ := List.mem_filter.mp h
    have out : tip p ∉ P := of_decide_eq_true v
    have out' := mt (both p m).mpr out
    refine routed_iff.mpr ⟨diagonal_of_reverse log.built.reverse m,.inr ?_,?_⟩
    all_goals have e := unit p m
    · change p.row ∉ P ∧ p.col ∉ P ∧ _
      cases eq : p.tipRow <;> simp [tip,bud,eq] at out out' e <;> simp [out,out',e]
    · intro present
      cases eq : p.tipRow <;> simp [tip,bud,eq] at out out' <;> contradiction
  have bi : Bipartite (setup s (Blocks.active A s) N).base B :=
    fun u v h => d.core.bi _ _ (routed_iff.mp h).1
  obtain ⟨W,⟨M,c,edges⟩,eq⟩ := initial.extend bi (log.chain.separate.apart.filter keep)
    diag (fun p m => by simpa using both p (List.mem_filter.mp m).1)
  have same : L.vertices = W := by
    ext z
    rw [sel,mem_footprint,eq,List.mem_toFinset]
    change z ∈ P ∨ OnDummy t z ↔ _
    by_cases present : z ∈ P
    · simp [present]
    rw [or_iff_right present,or_iff_right present]
    constructor
    · rintro ⟨e,m,h⟩
      rw [log.stored] at m
      obtain ⟨p,mp,he⟩ := mem_pairs.mp m
      rw [names_pair] at he
      subst e
      refine ⟨p,List.mem_filter.mpr ⟨mp,decide_eq_true ?_⟩,h⟩
      rcases h with rfl|rfl
      · exact present
      · exact mt (both p mp).mp present
    · rintro ⟨p,m,h⟩
      exact ⟨_,unit p (List.mem_filter.mp m).1,h⟩
  rw [← same] at c
  obtain ⟨σ,hσ,nz⟩ := Frozen.Selection.term_of_matching c cols d.core.bi
    (fun e h => (routed_iff.mp (edges _ h).1).1)
  refine ⟨σ,nz,fun i => ?_⟩
  have m : L.edge σ i ∈ M := hσ ▸ mem_image_of_mem (L.edge σ) (mem_univ i)
  exact (routed_iff.mp (edges _ m).1).2

end UMP.HI.Reverse
