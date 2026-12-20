import UMP.HIScaledForestTransfer
import UMP.ShellStaticForest

/-!
# Passing from the graph transfer to a genuine decoded forest

There are two reductions. The transfer preserves the live components and
dead-to-live flags. A subsequent triangular traversal may discard some of
these flags, for example at an invisible dead vertex. Only annihilating
equations on visible coordinates have to survive that second reduction.
-/
namespace UMP.HI.Face.Stair.Layout

open Shell Shell.TreeBasis Shell.HubCut

/-- Data needed by sparse recovery on one stage. The rows of the compact
table are absent from the runtime input. -/
structure Traversal (W X F : Type) (n : ℕ) where
  coeff : W → X → F
  rows : W → List X
  live : W → Bool
  edges : List (W × W)
  shape : List (W × W)
  decode : Pick W X → Selection n

namespace Traversal
variable {W X Y F V : Type} [Field F] {n : ℕ}
    {G H : W → W → Prop} {x : Selection n → W → F} {U : Selection n} {j : ℕ}

/-- Compact traversal certificate. Its completeness condition involves
only solutions of the signed equations that vanish off the output axes. -/
def Planned (p : Traversal W X F n) (H : W → W → Prop) : Prop :=
  ∃ (Y : Type) (a : W → Y → F) (l : List (Pick W Y)) (q : W → Prop),
    Same a p.coeff ∧ Build a p.live p.edges l q ∧ TreeBasis.edges l = p.shape ∧
    (∀ e ∈ l, H e.src e.dst) ∧
    ∀ z : W → F, (∀ i, p.live i = false → z i = 0) →
      (∀ e ∈ l, a e.src e.row * z e.dst = a e.dst e.row * z e.src) →
      Beta.Vanishes H a z

/-- Consistency of the compact obligation for arbitrary visible axes.
This theorem only proves existence; it does not generate the shape. -/
theorem exists_plan [Finite W] (sym : ∀ i j, H i j → H j i)
    (b : W → X → F) (rows : W → List X) (t : W → Bool)
    (decode : Pick W X → Selection n) :
    ∃ es shape, Planned ⟨b,rows,t,es,shape,decode⟩ H := by
  obtain ⟨es,l,q,build,actual,complete⟩ := exists_build sym b t
  exact ⟨es,TreeBasis.edges l,X,b,l,q,⟨fun _ h => h,fun _ _ _ => Iff.rfl⟩,
    build,rfl,actual,complete⟩

variable [DecidableEq W] {p : Traversal W X F n}

theorem Planned.space_le (plan : p.Planned H) :
    space H p.coeff (axis F p.live) ≤ space (tree p.edges) p.coeff (axis F p.live) := by
  obtain ⟨_,a,l,q,same,build,_,_,complete⟩ := plan
  apply Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp
  intro f hf
  rw [annihilate] at hf ⊢
  let z := fun i => f (axis F p.live i)
  have rows (e) (mem : e ∈ l) : a e.src e.row * z e.dst = a e.dst e.row * z e.src :=
    (same.ratio _ _ z).mpr (hf _ _ (build.actual e mem)) e.row
  have van := complete z (fun i hi => by simp [z,axis,hi]) rows
  exact fun i k edge => (same.ratio i k z).mp (van i k edge)

variable [DecidableEq F] [Fintype W]

def run (p : Traversal W X F n) : Forest W X F n × ℕ :=
  let z := Sparse.recover p.coeff p.rows p.shape
  (⟨tree p.edges,p.coeff,p.live,p.edges,z.1.getD [],p.decode⟩,z.2)

/-- Original row IDs on a valid pick, no synthetic path in the closure. -/
theorem Planned.recovered (plan : p.Planned H)
    (data : Supports (fun k i => p.coeff i k) p.rows) :
    let z := p.run
    (∃ q, Build p.coeff p.live p.edges z.1.picks q) ∧
    TreeBasis.edges z.1.picks = p.shape ∧
    (∀ e ∈ z.1.picks, H e.src e.dst) ∧
    z.2 ≤ p.shape.length + 4 * ∑ i, (p.rows i).length := by
  intro z
  obtain ⟨_,a,l,q,same,build,shape,actual,_⟩ := plan
  obtain ⟨⟨m,runEq,bm,pairs⟩,cost⟩ := Sparse.recover_spec data build same
  have eq : z.1.picks = m := by
    change (Sparse.recover p.coeff p.rows p.shape).1.getD [] = _
    rw [← shape,runEq]
    rfl
  rw [eq]
  refine ⟨⟨q,bm⟩,pairs.trans shape,?_,?_⟩
  · intro e mem
    have he : (e.src,e.dst) ∈ TreeBasis.edges m := List.mem_map_of_mem mem
    rw [pairs] at he
    obtain ⟨f,mf,hf⟩ := List.mem_map.mp he
    obtain ⟨hs,hd⟩ := Prod.mk.inj hf
    rw [← hs,← hd]
    exact actual f mf
  · change (Sparse.recover p.coeff p.rows p.shape).2 ≤ _
    rw [← shape]
    simpa [TreeBasis.edges] using cost

/-- Count the actual candidate pools, including unsuccessful tests within
a successful request. Width is the number of visible output axes. -/
theorem Planned.work (plan : p.Planned H)
    (data : Supports (fun k i => p.coeff i k) p.rows) :
    p.run.1.records.length ≤ Fintype.card {i // p.live i = true} ∧
    p.run.2 ≤ Fintype.card {i // p.live i = true} + 4 * ∑ i, (p.rows i).length := by
  obtain ⟨⟨q,build⟩,shape,_,cost⟩ := plan.recovered data
  have bound := TreeBasis.width build.independent
  rw [← shape,TreeBasis.edges,List.length_map] at cost
  exact ⟨by simpa [Forest.records] using bound,cost.trans (Nat.add_le_add_right bound _)⟩

/-- The local chart argument may use the whole graph, before either reduction. -/
def original (p : Traversal W X F n) (G : W → W → Prop) :=
  { p.run.1 with graph := G }

variable [Fintype X] [AddCommGroup V] [Module F V]

theorem Planned.sound (plan : p.Planned H)
    (data : Supports (fun k i => p.coeff i k) p.rows)
    (small : Preserves p.coeff H G) (hs : ∀ i k, H i k → H k i)
    (gs : ∀ i k, G i k → G k i)
    (c : Forest.Columns (p.original G) V)
    (pick : ∀ e ∈ p.run.1.picks, c.selected x U j e)
    (locate : ∀ R : Selection n, R ⊆ U → R.card = j → x R ≠ 0 → c.located (x R)) :
    p.run.1.Sound x U j := by
  obtain ⟨⟨q,build⟩,_⟩ := plan.recovered data
  refine ⟨⟨q,build⟩,fun _ _ h => Or.symm h,fun _ _ h => h,fun _ h => h,
    fun _ _ h => h,fun e mem => c.real (pick e mem) (TreeBasis.nonzero build.independent e mem),?_⟩
  intro R sub len
  have full : x R ∈ space G p.coeff (axis F p.live) := by
    obtain ⟨k,f,b,adj,eq⟩ := c.expansion _ (locate R sub len)
    rw [eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨f i,adj i,rfl⟩)
  rw [← small.span hs gs] at full
  have inc := plan.space_le full
  rw [← build.span _ (fun _ h => by simp [axis,h])] at inc
  obtain ⟨b,rep⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp inc
  let f := ray p.coeff (axis F p.live)
  let e : Fin p.run.1.picks.length ≃ Fin (p.run.1.picks.map f).length :=
    finCongr (by rw [List.length_map])
  refine ⟨p.run.1.picks.length,p.run.1.picks.get,fun i => b (e i),
    fun i => build.actual _ (List.get_mem _ _),?_⟩
  rw [← rep,← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  simp only [List.get_eq_getElem,List.getElem_map]
  rfl

end Traversal
end UMP.HI.Face.Stair.Layout
