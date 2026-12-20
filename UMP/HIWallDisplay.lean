import UMP.HIWallCanonical

/-!
# Physical images of the abstract endpoints in a sparse traversal

A visible endpoint can itself be a two-coordinate child record. The
inverse on visible images is confined to the independence proof. The
panel reads the signed combination of the two actual endpoints.
-/
namespace UMP.HI.Face.Stair.Layout.Traversal
open Shell Shell.TreeBasis Shell.HubCut PhaseLink.Reduced
variable {W X F V : Type} [Field F] [DecidableEq W] {n : ℕ}
    {G H : W → W → Prop} {x : UMP.Selection n → V → F} {U : UMP.Selection n} {j : ℕ}
    {p : Traversal W X F n} {v : W → V → F}

structure Displays (t : W → Bool) (v : W → V → F) : Prop where
  off : ∀ i, t i = false → v i = 0
  on : LinearIndependent F (fun i : {i // t i = true} => v i)

theorem Displays.retract {t : W → Bool} (h : Displays t v) :
    ∃ L : (V → F) →ₗ[F] (W → F), ∀ i, L (v i) = axis F t i := by
  let w := fun i : {i // t i = true} => v i
  let d := fun i : {i // t i = true} => axis F t i.val
  obtain ⟨L,eq⟩ := LinearMap.exists_extend ((Finsupp.linearCombination F d).comp h.on.repr)
  refine ⟨L,fun i => ?_⟩
  cases e : t i with
  | false => simp [h.off i e,axis,e]
  | true =>
    let a : {i // t i = true} := ⟨i,e⟩
    let b : Submodule.span F (Set.range w) := ⟨v i,Submodule.subset_span ⟨a,rfl⟩⟩
    have hz := LinearMap.congr_fun eq b
    rw [LinearMap.comp_apply,LinearMap.comp_apply,h.on.repr_eq_single a b rfl,
      Finsupp.linearCombination_single,one_smul] at hz
    exact hz

omit [DecidableEq W] in
theorem Planned.physical_span (plan : p.Planned H)
    (off : ∀ i, p.live i = false → v i = 0) :
    space H p.coeff v ≤ space (tree p.edges) p.coeff v := by
  obtain ⟨_,a,l,q,same,build,_,_,complete⟩ := plan
  apply Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp
  intro f hf
  rw [annihilate] at hf ⊢
  let z := fun i => f (v i)
  have rows (e) (mem : e ∈ l) : a e.src e.row * z e.dst = a e.dst e.row * z e.src :=
    (same.ratio _ _ z).mpr (hf _ _ (build.actual e mem)) e.row
  have van := complete z (fun i hi => by simp [z,off _ hi]) rows
  exact fun i k edge => (same.ratio i k z).mp (van i k edge)

variable [Fintype W] [DecidableEq F]

def displayPanel (p : Traversal W X F n) (v : W → V → F) : WallPanel V F n :=
  let f := p.run.1
  ⟨f.records,fun R => ((f.witness R).map (ray p.coeff v)).getD 0⟩

theorem Planned.display_independent (plan : p.Planned H)
    (data : Supports (fun k i => p.coeff i k) p.rows) (showV : Displays p.live v) :
    LinearIndependent F (fun i : Fin p.run.1.picks.length => ray p.coeff v (p.run.1.picks.get i)) := by
  obtain ⟨⟨q,build⟩,_⟩ := plan.recovered data
  obtain ⟨L,hL⟩ := showV.retract
  let e := finCongr (show p.run.1.picks.length =
      (out p.coeff p.live p.run.1.picks).length by simp [out])
  apply LinearIndependent.of_comp L
  convert build.independent.comp e e.injective using 1
  funext i
  simp only [Function.comp_apply,List.get_eq_getElem,out,List.getElem_map,ray,
    map_sub,map_smul,hL]
  rfl


theorem Planned.display_valid (plan : p.Planned H)
    (data : Supports (fun k i => p.coeff i k) p.rows) (showV : Displays p.live v)
    (small : Preserves p.coeff H G) (hs : ∀ i k, H i k → H k i)
    (gs : ∀ i k, G i k → G k i)
    (test : UMP.Selection n → ((V → F) →ₗ[F] F) → Prop)
    (link : ∀ R β, test R β ↔ β (x R) ≠ 0)
    (decode : ∀ e ∈ p.run.1.picks, ∀ β₀ : (V → F) →ₗ[F] F,
      β₀ (ray p.coeff v e) ≠ 0 →
      p.decode e ⊆ U ∧ (p.decode e).card = j ∧
      (∃ i l, ∀ z, ray p.coeff v e z ≠ 0 → z = i ∨ z = l) ∧
      ∀ β, test (p.decode e) β ↔ β (ray p.coeff v e) ≠ 0)
    (find : ∀ R : UMP.Selection n, R ⊆ U → R.card = j → ∀ β, test R β →
      ∃ e, G e.src e.dst ∧ β (ray p.coeff v e) ≠ 0) :
    (p.displayPanel v).Valid U j test := by
  let f := p.run.1
  let a := p.displayPanel v
  let z := ray p.coeff v
  let g := finCongr (show f.records.length = f.picks.length by simp [Forest.records])
  let u := fun i : Fin f.records.length => z (f.picks.get (g i))
  have ind : LinearIndependent F u :=
    (plan.display_independent data showV).comp g g.injective
  have facts (i : Fin f.records.length) :
      f.records.get i ⊆ U ∧ (f.records.get i).card = j ∧
      (∃ b l, ∀ w, u i w ≠ 0 → w = b ∨ w = l) ∧
      ∀ β, test (f.records.get i) β ↔ β (u i) ≠ 0 := by
    obtain ⟨β,nz⟩ := Module.Projective.exists_dual_ne_zero F (ind.ne_zero i)
    have eq : f.records.get i = p.decode (f.picks.get (g i)) := by
      rw [List.get_eq_getElem,List.get_eq_getElem]
      simp only [Forest.records,List.getElem_map]
      rfl
    rw [eq]
    exact decode _ (List.get_mem f.picks (g i)) β nz
  have scaled (i : Fin f.records.length) : ∃ c : Fˣ, x (f.records.get i) = c • u i :=
    ray_of_all_tests _ _ fun β =>
      not_iff_not.mp ((link _ _).symm.trans ((facts i).2.2.2 β))
  choose w hw using scaled
  have real : LinearIndependent F (fun i => x (f.records.get i)) := by
    rw [funext hw]
    exact ind.units_smul w
  have nd : f.records.Nodup :=
    List.nodup_iff_injective_get.mpr fun _ _ e => real.injective (congrArg x e)
  have read (i : Fin f.records.length) : a.read (f.records.get i) = u i := by
    change ((f.picks[f.records.idxOf (f.records.get i)]?).map z).getD 0 = _
    rw [show f.records.idxOf (f.records.get i) = i.val from nd.idxOf_getElem _ _,
      List.getElem?_eq_getElem (show i.val < f.picks.length from (g i).isLt)]
    rfl
  have reachable (e) (m : e ∈ f.picks) : ∃ i, u i = z e := by
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp m
    exact ⟨g.symm k,by simp only [u,g.apply_symm_apply,hk]⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro R mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show R ∈ f.records from mem)
    exact ⟨(facts i).1,(facts i).2.1⟩
  · change LinearIndependent F (fun i => a.read (f.records.get i))
    rw [funext read]
    exact ind
  · intro R mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show R ∈ f.records from mem)
    exact (read i).symm ▸ (facts i).2.2.1
  · intro R mem β
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show R ∈ f.records from mem)
    change β (a.read _) ≠ 0 ↔ _
    rw [read]
    exact ((facts i).2.2.2 β).symm
  · intro R sub len β good
    obtain ⟨e,edge,nz⟩ := find _ sub len β good
    obtain ⟨⟨q,build⟩,_⟩ := plan.recovered data
    have inside : z e ∈ space G p.coeff v := Submodule.subset_span ⟨e,edge,rfl⟩
    rw [← small.span hs gs] at inside
    have mem := plan.physical_span showV.off inside
    rw [← build.span _ showV.off] at mem
    obtain ⟨_,⟨i,rfl⟩,pass⟩ := span_iff_detect.mp mem β nz
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp (List.get_mem (f.picks.map z) i)
    obtain ⟨k,hk⟩ := reachable b hb
    refine ⟨f.records.get k,List.get_mem _ _,?_⟩
    change β (a.read _) ≠ 0
    rw [read,hk,eq]
    exact pass

end UMP.HI.Face.Stair.Layout.Traversal

namespace UMP.HI.Face.Stair.Layout.Traversal
variable {W V I F : Type} [Field F] [Fintype W] {t : W → Bool} {v : W → V → F}

/-- Coordinates inside a single child may overlap. Only different owners
have to use disjoint physical support. One-record owners include buds. -/
theorem Displays.of_blocks (owner : W → I)
    (off : ∀ i, t i = false → v i = 0)
    (apart : ∀ i j z, v i z ≠ 0 → v j z ≠ 0 → owner i = owner j)
    (localInd : ∀ b, LinearIndependent F
      (fun i : {i : {i // t i = true} // owner i.val = b} => v i.val.val)) :
    Displays t v := by
  classical
  refine ⟨off,Fintype.linearIndependent_iff.mpr ?_⟩
  intro c sum i
  let inside := fun j : {j // t j = true} => owner j.val = owner i.val
  apply Fintype.linearIndependent_iff.mp (localInd (owner i.val))
    (fun k => c k.val) _ ⟨i,rfl⟩
  funext z
  rw [Finset.sum_apply,Pi.zero_apply]
  by_cases on : ∃ a : {j // inside j}, v a.val.val z ≠ 0
  · obtain ⟨a,ha⟩ := on
    rw [← Fintype.sum_subtype_add_sum_subtype inside] at sum
    have eq := congrFun sum z
    rw [Pi.add_apply,Finset.sum_apply,Finset.sum_apply,Pi.zero_apply] at eq
    rw [Finset.sum_eq_zero (s := Finset.univ (α := {j // ¬inside j})) (fun j _ => ?_),
      add_zero] at eq
    · exact eq
    · have hz : v j.val.val z = 0 :=
        by_contra fun nz => j.property ((apart _ _ z nz ha).trans a.property)
      simp [hz]
  · apply Finset.sum_eq_zero
    intro a _
    have hz : v a.val.val z = 0 := by_contra (fun nz => on ⟨a,nz⟩)
    simp [hz]

end UMP.HI.Face.Stair.Layout.Traversal
