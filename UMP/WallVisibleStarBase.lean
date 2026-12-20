import UMP.WallVisibleBand
import UMP.WallRecoverRay

namespace UMP.HI.PhaseLink.Reduced.Static.Visible
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Face.Stair Face.Stair.Layout Shell.HubCut Shell.TreeBasis
open Records
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {j : ℕ} {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {prev : Cache n r N F} {k : ℕ}

/-! A low terminal uses a single signed coordinate. A helper with
invisible image and a unit coefficient gives a star in the same sparse
traversal used for a two-column terminal. The route is fixed before any
linear functional is applied. -/
open Shell.Chain.Band

variable {ends : List (End n r N F)} {i l : ℕ}

abbrev Routes (prev : Cache n r N F) (ends : List (End n r N F)) :=
  Vertex prev ends → Option (List (Records.Pair n r N F))

section
variable (s Z t j H prev ends) (reach : Routes prev ends)

def image (a : Vertex prev ends) := value s Z t j H prev (key prev ends a)

def unitCol (a : Vertex prev ends) : UnitColumn F :=
  if a = helper prev ends then (∅ : UnitColumn F).insert 0 1 else ∅

def spokes : EdgesFor prev ends :=
  ((List.finRange (size prev ends)).filter fun a => (reach a).isSome).map
    (Prod.mk (helper prev ends))

def recover (e : Pick (Vertex prev ends) ℕ) :=
  (reach (if e.src = helper prev ends then e.dst else e.src)).getD []

def star : Packet n r N F :=
  packet s Z t j H prev ends (unitCol prev ends) (spokes prev ends reach)
    (recover prev ends reach)

theorem image_helper : image s Z t j H prev ends (helper prev ends) = 0 := by
  rw [image,key_helper]
  rfl

theorem helper_coeff (m : ℕ) :
    (star s Z t j H prev ends reach).coeff (helper prev ends) m = if m = 0 then 1 else 0 := by
  by_cases e : m = 0
  · subst m; simp [Packet.coeff,star,packet,unitCol]
  · simp [Packet.coeff,star,packet,unitCol,e,Ne.symm e]

theorem helper_ray (a : Vertex prev ends) :
    let g := star s Z t j H prev ends reach
    ray g.coeff g.image ⟨helper prev ends,a,0⟩ = image s Z t j H prev ends a := by
  let g := star s Z t j H prev ends reach
  have zero : g.image (helper prev ends) = 0 := image_helper s Z t j H prev ends
  have one : g.coeff (helper prev ends) 0 = 1 := by rw [helper_coeff,ite_eq_left rfl]
  change g.coeff (helper prev ends) 0 • g.image a - g.coeff a 0 • g.image (helper prev ends) = _
  rw [one,zero,smul_zero,sub_zero,one_smul]
  rfl

omit [Field F] in
theorem mem_spokes (u v : Vertex prev ends) :
    (u,v) ∈ spokes prev ends reach ↔
      u = helper prev ends ∧ ∃ xs, reach v = some xs := by
  simp [spokes,Option.isSome_iff_exists]
  grind

theorem star_count :
    let g := star s Z t j H prev ends reach
    g.edges.length ≤ g.size ∧ (∑ a, (g.col a).keys.length) = 1 ∧
      g.size ≤ ends.length + 1 := by
  have one (a : Vertex prev ends) :
      (unitCol prev ends a).keys.length = if a = helper prev ends then 1 else 0 := by
    by_cases eq : a = helper prev ends <;>
      simp [UnitColumn.length_keys,unitCol,eq,UnitColumn.size_insert]
  refine ⟨?_,?_,size_le _ _⟩
  · change (spokes prev ends reach).length ≤ size prev ends
    rw [spokes,List.length_map]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  · change (∑ a, (unitCol prev ends a).keys.length) = 1
    simp [one]

variable [DecidableEq F]

theorem star_work :
    let g := star s Z t j H prev ends reach
    let z := Planner.sparse g.coeff g.rows g.live g.edges
    let p := g.traversal s Z t j H
    z.firstPops + z.result.pinnedPops + z.result.freePops + z.candidates + p.run.2 ≤
      6 * ends.length + 12 := by
  intro g z p
  obtain ⟨edges,keys,vertices⟩ := star_count s Z t j H prev ends reach
  have cost := g.work s Z t j H
  dsimp only [z,p,g] at *
  omega

/-- A selected signed direction gives one actual route. The two possible
orientations choose the same route and differ by a unit, even over F₂. -/
theorem selected (e : Pick (Vertex prev ends) ℕ)
    (m : e ∈ ((star s Z t j H prev ends reach).traversal s Z t j H).run.1.picks)
    (nz : ray (star s Z t j H prev ends reach).coeff
      (star s Z t j H prev ends reach).image e ≠ 0) :
    let g := star s Z t j H prev ends reach
    ∃ a, reach a = some (g.path e) ∧
      (ray g.coeff g.image e = image s Z t j H prev ends a ∨
       ray g.coeff g.image e = -image s Z t j H prev ends a) := by
  intro g
  have actual : tree (spokes prev ends reach) e.src e.dst :=
    ((g.planned s Z t j H).recovered g.supports).2.2.1 e m
  have zero : g.image (helper prev ends) = 0 := image_helper s Z t j H prev ends
  have cf : g.coeff (helper prev ends) e.row = if e.row = 0 then 1 else 0 :=
    helper_coeff s Z t j H prev ends reach e.row
  have form : ray g.coeff g.image e = g.coeff e.src e.row • g.image e.dst -
      g.coeff e.dst e.row • g.image e.src := rfl
  change ray g.coeff g.image e ≠ 0 at nz
  rcases actual with left|right
  · obtain ⟨eq,xs,hx⟩ := (mem_spokes _ _ _ _ _).mp left
    refine ⟨e.dst,?_,.inl ?_⟩
    · change reach e.dst = some (recover prev ends reach e)
      rw [recover,ite_eq_left eq,hx]
      rfl
    · rw [form,eq,zero,cf,smul_zero,sub_zero] at nz ⊢
      by_cases a : e.row = 0
      · rw [ite_eq_left a,one_smul]; rfl
      · exact (nz (by rw [ite_eq_right a,zero_smul])).elim
  · obtain ⟨eq,xs,hx⟩ := (mem_spokes _ _ _ _ _).mp right
    refine ⟨e.src,?_,.inr ?_⟩
    · change reach e.src = some (recover prev ends reach e)
      rw [recover,eq]
      split
      · rename_i r
        rw [← r,hx]; rfl
      · rw [hx]; rfl
    · rw [form,eq,zero,cf,smul_zero,zero_sub] at nz ⊢
      by_cases a : e.row = 0
      · rw [ite_eq_left a,one_smul]; rfl
      · exact (nz (by rw [ite_eq_right a,zero_smul,neg_zero])).elim
end

theorem image_two (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (hi : i < l)
    (a : Vertex prev (bucket s Z t j H prev l i)) :
    Two (image s Z t j H prev (bucket s Z t j H prev l i) a) := by
  have mem := key_cases c cut (ends := bucket s Z t j H prev l i)
    (fun _ m => ((bucket_mem hi).mp m).1) a
  rcases mem.2 with eq|⟨x,mx,_,eq,_⟩
  · rw [image,eq]
    exact ⟨.inl (lookupTip s Z t j H),.inl (lookupTip s Z t j H),fun _ n => (n rfl).elim⟩
  have m := ((bucket_mem hi).mp mx).1
  have pair := table_sparse c cut valid m
  rw [image,← eq,value,(label_spec c cut m).2,side]
  split
  · exact pair.2
  · exact pair.1.two

end UMP.HI.PhaseLink.Reduced.Static.Visible
