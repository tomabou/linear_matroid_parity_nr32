import UMP.WallFoldPanel

/-! # Sparse forest transfer on a quotient of each axis

Keep a physical continuation for every output edge, including the edges
added for extra rows. Projecting a loop loses no nonzero minor. -/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeBasis TreeTransfer TreeTransfer.Twins Beta HubCut UMP.Restore
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {K : Type} [DecidableEq K]
    {M : Matrix (Position m) (Position m) F} {a g : Position m → ℕ} {h p f top : ℕ}

namespace Fold
variable {J : Type} [DecidableEq J]
    (ck : Position m → K) (rk : Position m → J)
    (B : Position m → Position m → F) (live : Position m → Bool)

def table (y : Idx rk) (x : Idx ck) := B (pick rk y) (pick ck x)

def runWith (rows : Idx rk → List (Idx ck)) (cols : Idx ck → List (Idx rk))
    (l : LayerEdges m) :=
  let s := tag ck
  let mask := live ∘ pick rk
  let b := label F mask
  let D := fun x => (cols x).filterMap (toLive F mask)
  let z := Planner.thin D (Twins.published s (input l))
  let e := z.state.es.map Prod.swap
  let extra := (positions m).filter fun u => decide (u ≠ pick rk (tag rk u))
  let o := Twins.run (group rk) mask extra (fun u x => B u (pick ck x)) b D e rows (keys rk)
  (z.pinnedPops+z.freePops,o.1,o.2.map (back ck l))

def run (l : LayerEdges m) :=
  let A := table ck rk B
  runWith ck rk B live (byRow A (keys ck))
    (fun x => (keys rk).filter fun y => decide (A y x ≠ 0)) l

def weight :=
  let A := table ck rk B
  let D := byCol A (live ∘ pick rk) (keys rk)
  3*(keys ck).length + 5*nnz (keys ck) D + 6*nnz (keys rk) (byRow A (keys ck))

theorem run_spec (l : LayerEdges m) {G : Position m → Position m → Prop}
    {c : Position m → Unit → F}
    (same : ∀ u, B (pick rk (tag rk u)) = B u)
    (copy : ∀ u v, B u (pick ck (tag ck v)) = B u v)
    (mark : ∀ u, live (pick rk (tag rk u)) = live u)
    (align : ∀ u, Live c u ↔ UMP.Connect.Live (Beta.restrict B id (label F live)) u)
    (prior : Preserves c (tree l) G) (symm : ∀ i j, G i j → G j i) :
    let o := Fold.run ck rk B live l
    Preserves (label F live) (tree (Twins.pairs o.2.2)) (Lift G B id) ∧
    o.1 ≤ 2*l.length ∧ o.2.1 ≤ weight ck rk B live ∧
    o.2.2.length ≤ o.2.1 + (keys rk).length + (positions m).length ∧
    ∀ e ∈ oriented o.2.2, tree l e.x e.y ∧ UMP.Restore.minor (B e.i) (B e.j) e.x e.y ≠ 0 := by
  let s := tag ck
  let g := group rk
  let mask := live ∘ pick rk
  let b := label F mask
  let A := table ck rk B
  let W := fun u x => B u (pick ck x)
  let D := byCol A mask (keys rk)
  let z := Planner.thin D (Twins.published s (input l))
  let es := z.state.es.map Prod.swap
  let extra := (positions m).filter fun u => decide (u ≠ pick rk (tag rk u))
  let S := byRow A (keys ck)
  let out := Twins.run g mask extra W b D es S (keys rk)
  have sameR : ∀ u, W (g.rep (g.key u)) = W u := by
    intro u
    unfold W
    rw [show g.rep (g.key u) = pick rk (tag rk u) from rfl,same]
  have sameC : unpack s W = B := by funext u v; exact copy u v
  have coverExtra : ∀ u, u ≠ g.rep (g.key u) → u ∈ extra :=
    fun u ne => List.mem_filter.mpr ⟨allPositions u,decide_eq_true ne⟩
  have sameL : ∀ u, Live (label F live) (id u) ↔ Live b (g.key u) := by
    intro u
    rw [← flag,show b = label F mask from rfl,← flag]
    exact (congrArg (· = true) (mark u).symm).to_iff
  have col : Supports (Beta.restrict (W ∘ g.rep) id b) D :=
    listed A mask _ (distinct_keys rk) (all_keys rk)
  have incoming : Preserves (coeff W id (label F live) ∘ s) (tree (Twins.pairs (input l))) G := by
    have h : (coeff W id (label F live) ∘ s) = fun v r => B r.val v := by
      funext v r
      exact copy r.val v
    rw [h,input_eq]
    refine ⟨prior.sub,?_,?_⟩
    · intro color ok i j e li lj
      exact prior.connected _ (fun u v w h k => ok u v w ((align _).mp h) ((align _).mp k))
        i j e ((align _).mpr li) ((align _).mpr lj)
    · rintro i dead ⟨j,e,lj⟩
      obtain ⟨v,w,lv⟩ := prior.marked i (mt (align i).mp dead) ⟨j,e,(align _).mpr lj⟩
      exact ⟨v,w,(align _).mp lv⟩
  obtain ⟨cov,nd,sub,pops⟩ := thin_cover col (live_coeff sameR sameL)
    (published_preserves incoming) (push_symm s symm)
  have unique : ∀ y, (S y).Nodup := fun _ => (distinct_keys ck).filter _
  have hit : ∀ y x, x ∈ S y ↔ (W ∘ g.rep) y x ≠ 0 := by
    intro y x
    simp only [S,byRow,List.mem_filter,all_keys,true_and,decide_eq_true_eq]
    rfl
  obtain ⟨kept,_,valid,cost,len⟩ := Twins.run_spec sameR coverExtra (flag mask) sameL col
    cov nd unique hit (fun i _ => all_keys rk i) (all_keys ck) []
  change Preserves (label F live) (tree (Twins.pairs out.2)) (Lift (Push s G) W id) at kept
  rw [lift_push,sameC] at kept
  have small : es.length ≤ (keys ck).length := size_of_nodup (all_keys ck) nd
  have ok : ∀ e ∈ out.2.map (back ck l), Valid B (l ++ l.map Prod.swap) e := by
    intro e mem
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mem
    obtain ⟨edge,nz⟩ := valid w mw
    obtain ⟨v,mv,found,x,y⟩ := restore_spec (sub _ _ edge)
    have vm : v ∈ oriented (input l) := by
      rcases List.mem_append.mp mv with left | right
      · exact List.mem_append_left _ (List.mem_filter.mp left).1
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp right
        exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mp hq).1)
    have me : tree l v.i v.j := by
      rw [← input_eq l,oriented_iff]
      exact ⟨v,vm,rfl,rfl⟩
    change Twins.restore (tag ck) (input l) (w.x,w.y) = some v at found
    simp only [back,found,Option.getD_some]
    constructor
    · rcases me with left|right
      · exact List.mem_append_left _ left
      · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.swap) right)
    · rw [← sameC]
      simp only [UMP.Restore.minor,unpack,x,y]
      exact nz
  change Preserves _ (tree (Twins.pairs (out.2.map (back ck l)))) _ ∧
    z.pinnedPops+z.freePops ≤ _ ∧ out.1 ≤ _ ∧ (out.2.map (back ck l)).length ≤ out.1 + _ + _ ∧
    ∀ e ∈ oriented (out.2.map (back ck l)), _
  rw [back_pairs,List.length_map]
  refine ⟨kept,pops.trans (Nat.mul_le_mul_left _ ((Twins.published_length _ _).trans
    (List.length_map _).le)),cost.trans (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ small) le_rfl) le_rfl),
    len.trans (Nat.add_le_add le_rfl (List.length_filter_le _ _)),?_⟩
  intro e mem
  obtain ⟨edge,nz⟩ := oriented_valid ok e mem
  refine ⟨?_,nz⟩
  rcases List.mem_append.mp edge with h|h
  · exact .inl h
  obtain ⟨⟨u,v⟩,m,equal⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (v,u) = (e.x,e.y) from equal)
  exact .inr m

end Fold
end UMP.Shell.Chain.Probe.Sweep
