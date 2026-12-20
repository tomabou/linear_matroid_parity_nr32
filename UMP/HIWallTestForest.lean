import UMP.HIWallTestCache
import UMP.HIScaledForestBuild

/-! # From arbitrary successful probes to an actual sparse forest pass

The two quantifier orders are different. Recovery first fixes a decoded
support, then compares *all* tests. Spanning only asks to find an edge
for the current test, even before the graph reduction.
-/

namespace UMP.HI.Face.Stair.Layout.Traversal

open Shell Shell.TreeBasis Shell.HubCut

variable {W X F : Type} [Field F] [DecidableEq W] [Fintype W] [DecidableEq F] {n : ℕ}
    {G H : W → W → Prop} {x : Selection n → W → F} {U : Selection n} {j : ℕ}
    {p : Traversal W X F n}

theorem Planned.probe (plan : p.Planned H)
    (data : Supports (fun k i => p.coeff i k) p.rows)
    (small : Preserves p.coeff H G) (hs : ∀ i k, H i k → H k i)
    (gs : ∀ i k, G i k → G k i)
    (test : Selection n → ((W → F) →ₗ[F] F) → Prop)
    (link : ∀ R β, test R β ↔ β (x R) ≠ 0)
    (decode : ∀ e ∈ p.run.1.picks, ∀ β₀ : (W → F) →ₗ[F] F,
      β₀ (p.run.1.dir e) ≠ 0 →
      ∃ R, (R = p.decode e ∧ R ⊆ U ∧ R.card = j) ∧
        ∀ β, test R β ↔ β (p.run.1.dir e) ≠ 0)
    (find : ∀ R : Selection n, R ⊆ U → R.card = j → ∀ β, test R β →
      ∃ e, G e.src e.dst ∧ β (p.run.1.dir e) ≠ 0) :
    p.run.1.Sound x U j := by
  obtain ⟨⟨q,build⟩,_⟩ := plan.recovered data
  refine ⟨⟨q,build⟩,fun _ _ h => Or.symm h,fun _ _ h => h,fun _ h => h,
    fun _ _ h => h,?_,?_⟩
  · intro e mem
    have nz : p.run.1.dir e ≠ 0 := TreeBasis.nonzero build.independent e mem
    obtain ⟨R,⟨rfl,sub,num⟩,scale⟩ := recover_from_probe
      (ok := fun R => R = p.decode e ∧ R ⊆ U ∧ R.card = j) test link (decode e mem) nz
    exact ⟨sub,num,scale⟩
  intro R sub len
  have full : x R ∈ space G p.coeff (axis F p.live) := by
    apply span_iff_detect.mpr
    intro β hit
    obtain ⟨e,edge,good⟩ := find R sub len β ((link _ _).mpr hit)
    exact ⟨p.run.1.dir e,⟨e,edge,rfl⟩,good⟩
  rw [← small.span hs gs] at full
  have inc := plan.space_le full
  rw [← build.span _ (fun _ m => by simp [axis,m])] at inc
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

end UMP.HI.Face.Stair.Layout.Traversal

namespace UMP.HI.PhaseLink.Reduced.Static

set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse Face.Stair Face.Stair.Layout
open Shell.HubCut Shell.TreeBasis

variable {F X : Type} [Field F] [DecidableEq F] {n r N j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Finset (Node n r N)} {prev : Cache n r N F} {k : ℕ}
    {p : Traversal (Node n r N ⊕ Node n r N) X F n}
    {G D : (Node n r N ⊕ Node n r N) → (Node n r N ⊕ Node n r N) → Prop}

set_option maxHeartbeats 1000000 in
theorem forest_cached_valid (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ∀ C, ExternalBuds.Child ((setup s Z N).frozen t j).positivePart H C →
      CorrectAt s Z t j ps C (prev C))
    (pos : 0 < k) (plan : p.Planned D)
    (data : Supports (fun m i => p.coeff i m) p.rows)
    (small : Preserves p.coeff D G) (ds : ∀ i l, D i l → D l i)
    (gs : ∀ i l, G i l → G l i)
    (decode : ∀ e ∈ p.run.1.picks, ∀ β₀ : (Node n r N ⊕ Node n r N → F) →ₗ[F] F,
      β₀ (p.run.1.dir e) ≠ 0 →
      ∃ R, (R = p.decode e ∧ R ⊆ localSupport univ H ∧ R.card = k) ∧
        ∀ β, Named.LocalTest s Z t j ps H R β ↔ β (p.run.1.dir e) ≠ 0)
    (find : ∀ R : UMP.Selection n, R ⊆ localSupport univ H → R.card = k →
      ∀ β, CachedProbe s Z t j ps H prev R β →
        ∃ e, G e.src e.dst ∧ β (p.run.1.dir e) ≠ 0) :
    (WallPanel.forest p.run.1).Valid (localSupport univ H) k (Named.LocalTest s Z t j ps H) := by
  have link := Named.localTest_iff s Z t j ps H
  refine WallPanel.forest_valid
    (plan.probe data small ds gs _ link decode ?_) link
  intro R sub num β probe
  have all : localSupport R H = R := filter_eq_self.mpr (fun _ m => (mem_filter.mp (sub m)).2)
  refine find R sub num β (cached_probe c cut valid β ?_)
  rw [positive_local_column_eq c cut (by rw [all,num]; exact pos)]
  exact (link R β).mp probe

end UMP.HI.PhaseLink.Reduced.Static

namespace UMP.HI.Face.Stair.Wall

/-- Truncation to the old support can reject a valid new column. Both
true tests pass over every field, including fields of characteristic two. -/
theorem truncation_example (F : Type) [Field F] :
    let X : Matrix (Fin 3) (Fin 3) F := !![0,1,0; -1,0,-1; 0,1,0]
    let before : Matrix (Fin 3) (Fin 2) F := !![1,0; 0,1; 0,0]
    let after : Matrix (Fin 3) (Fin 2) F := !![0,0; 0,1; 1,0]
    let truncated : Matrix (Fin 3) (Fin 2) F := !![0,0; 0,1; 0,0]
    (pull X before).det = 1 ∧ (pull X after).det = 1 ∧ (pull X truncated).det = 0 := by
  simp [pull,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_succ]

end UMP.HI.Face.Stair.Wall
