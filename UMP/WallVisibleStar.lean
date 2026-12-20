import UMP.WallVisibleStarBase

namespace UMP.HI.PhaseLink.Reduced.Static.Visible
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Face.Stair Face.Stair.Layout Shell.HubCut Shell.TreeBasis
open Records
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {j : ℕ} {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {prev : Cache n r N F} {k : ℕ}

open Shell.Chain.Band
variable {i l : ℕ}

set_option maxHeartbeats 400000 in
theorem represents_of_displays [DecidableEq F]
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) {es : List (End n r N F)}
    (visible : ∀ a : Vertex prev es, Two (image s Z t j H prev es a))
    (reach : Routes prev es)
    (showV : Traversal.Displays (star s Z t j H prev es reach).live (star s Z t j H prev es reach).image)
    (restore : ∀ a xs, reach a = some xs →
      image s Z t j H prev es a ≠ 0 →
      Packet.listed s Z t j H prev (i+1) xs ∧
      ∀ β : Packet.Action n r N F,
        β (image s Z t j H prev es a) ≠ 0 →
        Packet.minor s Z t j ps H prev (i+1) xs β)
    (detect : ∀ xs, Packet.listed s Z t j H prev (i+1) xs →
      ∀ β, Packet.minor s Z t j ps H prev (i+1) xs β →
      ∃ a ys, reach a = some ys ∧
        β (image s Z t j H prev es a) ≠ 0) :
    (star s Z t j H prev es reach).Represents
      s Z t j ps H prev (i+1) := by
  let g := star s Z t j H prev es reach
  have pres : Preserves g.coeff (tree g.edges) (tree g.edges) :=
    ⟨fun _ _ a => a,fun _ a => a,fun _ _ a => a⟩
  refine Packet.represents_of_one_way (g := g) (G := tree g.edges) c cut valid (Nat.succ_pos _) showV ?_
    pres (fun _ _ a => Or.symm a) ?_
  · intro e m nz
    obtain ⟨a,ha,eq⟩ := selected s Z t j H prev es reach e m nz
    have two := visible a
    rcases eq with eq|eq
    · rw [eq] at nz ⊢
      obtain ⟨listed,pass⟩ := restore a _ ha nz
      exact ⟨listed,two,pass⟩
    · rw [eq] at nz ⊢
      obtain ⟨listed,pass⟩ := restore a _ ha (neg_ne_zero.mp nz)
      obtain ⟨x,y,b⟩ := two
      refine ⟨listed,⟨x,y,fun z ne => b z (neg_ne_zero.mp ne)⟩,?_⟩
      intro β βnz
      rw [map_neg] at βnz
      exact pass β (neg_ne_zero.mp βnz)
  · intro xs listed β nz
    obtain ⟨a,ys,hy,pass⟩ := detect xs listed β nz
    have edge : tree (spokes prev es reach) (helper prev es) a :=
      Or.inl ((mem_spokes prev es reach (helper prev es) a).mpr ⟨rfl,ys,hy⟩)
    let e : Pick (Vertex prev es) ℕ := ⟨helper prev es,a,0⟩
    have he : β (ray g.coeff g.image e) ≠ 0 := by
      have eq : ray g.coeff g.image e = image s Z t j H prev es a :=
        helper_ray s Z t j H prev es reach a
      rw [eq]
      exact pass
    exact ⟨e,edge,he⟩

set_option maxHeartbeats 400000 in
theorem represents [DecidableEq F]
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (hi : i < l)
    (reach : Routes prev (bucket s Z t j H prev l i))
    (restore : ∀ a xs, reach a = some xs →
      image s Z t j H prev (bucket s Z t j H prev l i) a ≠ 0 →
      Packet.listed s Z t j H prev (i+1) xs ∧
      ∀ β : Packet.Action n r N F,
        β (image s Z t j H prev (bucket s Z t j H prev l i) a) ≠ 0 →
        Packet.minor s Z t j ps H prev (i+1) xs β)
    (detect : ∀ xs, Packet.listed s Z t j H prev (i+1) xs →
      ∀ β, Packet.minor s Z t j ps H prev (i+1) xs β →
      ∃ a ys, reach a = some ys ∧
        β (image s Z t j H prev (bucket s Z t j H prev l i) a) ≠ 0) :
    (star s Z t j H prev (bucket s Z t j H prev l i) reach).Represents
      s Z t j ps H prev (i+1) :=
  represents_of_displays c cut valid (image_two c cut valid hi) reach
    (packet_displays c cut valid hi _ _ _) restore detect

end UMP.HI.PhaseLink.Reduced.Static.Visible
