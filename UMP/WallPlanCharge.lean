import UMP.WallPlanThin

/-!
# Only one sparse seed test per child

The marked forest gives one orientation of each retained edge. Process
that orientation alone. Even after a negative test, all possible pivots
in the reverse orientation are certified by the same family of minors.
Count the whole candidate pool of every attempted test, whether the
search reaches the end or stops early.
-/
namespace UMP.Shell.TreeBasis.Planner
open UMP.Restore HubCut

variable {W X F : Type} [Field F] {a : W → X → F} {D : W → List X}
    {t : W → Bool} {es : List (W × W)} {ps : List (Pick W X)}
    {s : State W X} {G : W → W → Prop}

def forward (D : W → List X) (es : List (W × W)) : List (Pick W X) :=
  es.filterMap fun ij => (D ij.1).head?.map fun x => ⟨ij.1,ij.2,x⟩

theorem forward_edges (live : ∀ e ∈ es, D e.1 ≠ []) :
    edges (forward D es) = es := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    have hd := live p List.mem_cons_self
    have tl := ih (fun e h => live e (List.mem_cons_of_mem _ h))
    cases eq : D p.1 with
    | nil => exact (hd eq).elim
    | cons x xs =>
      unfold forward edges at *
      simp [eq,tl]

theorem forward_valid (d : Supports (fun x i => a i x) D) :
    Valid (tree es) a (forward D es) := by
  intro p hp
  obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp hp
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨Or.inl he,(d.hit _ x).mp (List.mem_of_mem_head? hx)⟩

theorem Fixed.both (h : Fixed G a t ps s) (v : Valid G a ps) (eq : edges ps = es)
    (adj : Valid (tree es) a (arcs D es)) :
    Fixed G a t (arcs D es) s := by
  refine { h with ready := ?_ }
  intro r hr hi hj y
  have edge := (adj r hr).1
  rw [← eq] at edge
  rcases edge with e|e
  · obtain ⟨p,hp,ee⟩ := List.mem_map.mp e
    obtain ⟨hs,hd⟩ := Prod.mk.inj ee
    have nz := (v p hp).2
    have ready := h.ready p hp
    unfold Tested at ready
    rw [hs,hd] at ready
    rw [hs] at nz
    exact all_minor nz (ready hi hj) _ _
  · obtain ⟨p,hp,ee⟩ := List.mem_map.mp e
    obtain ⟨hs,hd⟩ := Prod.mk.inj ee
    have nz := (v p hp).2
    have ready := h.ready p hp
    unfold Tested at ready
    rw [hs,hd] at ready
    rw [hs] at nz
    have eq := all_minor nz (ready hj hi) y r.row
    simpa only [minor,mul_comm (a r.dst y),mul_comm (a r.dst r.row)] using eq

variable [DecidableEq W] [DecidableEq F] [Fintype W]

/-- Instrument the same decisions as `trySeed`, retaining the state and
a charge for all candidates, also when the sparse search fails. -/
def charged (a : W → X → F) (D : W → List X) (t : W → Bool) :
    List (Pick W X) → State W X × ℕ
  | [] => (seeds a D t [],0)
  | p::ps =>
    let r := charged a D t ps
    if p.src ∉ r.1.q ∧ p.dst ∉ r.1.q then
      let k := some (p.dst,p.row)
      let s := match Sparse.ask a D p.src k with
        | none => r.1
        | some x => seed r.1 p x
      (s,r.2 + (Sparse.candidates D p.src k).length)
    else r

theorem charged_eq (a : W → X → F) (D : W → List X) (t : W → Bool)
    (ps : List (Pick W X)) : (charged a D t ps).1 = seeds a D t ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [charged,seeds,← ih]
    dsimp only [trySeed]
    split <;> rfl

theorem charged_le (a : W → X → F) (D : W → List X) (t : W → Bool)
    (ps : List (Pick W X)) :
    (charged a D t ps).2 ≤
      (ps.map fun p => (TreeTransfer.pool D p.dst p.src).length).sum := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [charged,List.map_cons,List.sum_cons]
    split
    · dsimp only [Sparse.candidates]
      omega
    · exact ih.trans (Nat.le_add_left _ _)

theorem charged_spec (d : Supports (fun x i => a i x) D)
    (live : ∀ e ∈ es, D e.1 ≠ []) (fresh : (es.map Prod.snd).Nodup) (t : W → Bool) :
    let r := charged a D t (forward D es)
    Fixed (tree es) a t (arcs D es) r.1 ∧
    r.2 ≤ 2 * (∑ i ∈ (es.map Prod.snd).toFinset, (D i).length) + es.length := by
  have eq := forward_edges live
  constructor
  · rw [charged_eq]
    exact (seeds_spec d (forward_valid d)).both (forward_valid d) eq (valid d)
  · have nodup : ((es.map Prod.swap).map Prod.fst).Nodup := by
      simpa [Function.comp_def] using fresh
    have h := TreeTransfer.pool_total D nodup
    apply (charged_le _ _ _ _).trans
    generalize forward D es = l at eq ⊢
    subst es
    simpa [edges,Function.comp_def] using h

end UMP.Shell.TreeBasis.Planner
