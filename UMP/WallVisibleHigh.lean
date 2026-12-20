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

/-! The complete high-band graph. Columns are indexed by reachable
predecessors, and a physical tail edge carries its two projected vertices.
A selected row and a representative of the selected edge reconstruct
one fixed path. No enumeration of supports or of all pairs of paths is
used here. Construction of all columns may still be dense. -/

variable {I : Type} {ends : List (End n r N F)} {i l : ℕ}

section
variable (s Z t j H prev ends) (us : List I) (xy : List (I × I))
    (owner : I → Vertex prev ends) (A' : I → Vertex prev ends → F)
    (path : I → I → I → List (Records.Pair n r N F))

def highDir (u x y : I) :=
  A' u (owner x) • image s Z t j H prev ends (owner y) -
  A' u (owner y) • image s Z t j H prev ends (owner x)

def highCol (v : Vertex prev ends) : UnitColumn F :=
  UnitColumn.ofList ((List.finRange us.length).map fun i => (i.val,A' (us.get i) v))

def highEdges : EdgesFor prev ends :=
  xy.map (fun q => (owner q.1,owner q.2))

def oriented (e : Pick (Vertex prev ends) ℕ) (q : I × I) : Bool :=
  decide ((owner q.1 = e.src ∧ owner q.2 = e.dst) ∨
    (owner q.1 = e.dst ∧ owner q.2 = e.src))

def highPath (e : Pick (Vertex prev ends) ℕ) : List (Records.Pair n r N F) :=
  match us[e.row]?, xy.find? (oriented prev ends owner e) with
  | some u, some (x,y) => path u x y
  | _, _ => []

def high : Packet n r N F :=
  packet s Z t j H prev ends (highCol prev ends us A') (highEdges prev ends xy owner)
    (highPath prev ends us xy owner path)

theorem high_coeff (a : Vertex prev ends) (b : Fin us.length) :
    (high s Z t j H prev ends us xy owner A' path).coeff a b.val = A' (us.get b) a := by
  let rows := (List.finRange us.length).map (fun i => (i.val,A' (us.get i) a))
  have eq : ((UnitColumn.ofList rows)[b.val]?) = some (A' (us.get b) a) := by
    apply UnitColumn.getElem?_ofList_of_mem (k := b.val) (by simp)
    · rw [List.pairwise_map]
      apply (List.nodup_finRange _).imp
      intro u v ne
      exact beq_eq_false_iff_ne.mpr fun e => ne (Fin.ext e)
    · exact List.mem_map.mpr ⟨b,List.mem_finRange _,rfl⟩
  exact congrArg (fun z => z.getD 0) eq

theorem high_zero (a : Vertex prev ends) (b : ℕ) (out : ¬b < us.length) :
    (high s Z t j H prev ends us xy owner A' path).coeff a b = 0 := by
  let rows := (List.finRange us.length).map (fun i => (i.val,A' (us.get i) a))
  have eq : ((UnitColumn.ofList rows)[b]?) = none := by
    apply UnitColumn.getElem?_ofList_of_contains_eq_false
    apply Bool.eq_false_iff.mpr
    intro m
    obtain ⟨u,mu,ev⟩ := List.mem_map.mp (List.contains_iff_mem.mp m)
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp mu
    exact out (ev ▸ z.isLt)
  exact congrArg (fun z => z.getD 0) eq

theorem high_direction (b : Fin us.length) (x y : I) :
    let g := high s Z t j H prev ends us xy owner A' path
    ray g.coeff g.image ⟨owner x,owner y,b.val⟩ =
      highDir s Z t j H prev ends owner A' (us.get b) x y := by
  intro g
  change g.coeff (owner x) b.val • g.image (owner y) -
    g.coeff (owner y) b.val • g.image (owner x) = _
  rw [high_coeff,high_coeff]
  rfl

omit [Field F] in
theorem high_edge (e : Pick (Vertex prev ends) ℕ)
    (edge : tree (highEdges prev ends xy owner) e.src e.dst) :
    ∃ x y, (x,y) ∈ xy ∧ xy.find? (oriented prev ends owner e) = some (x,y) ∧
      ((owner x = e.src ∧ owner y = e.dst) ∨ (owner x = e.dst ∧ owner y = e.src)) := by
  cases eq : xy.find? (oriented prev ends owner e) with
  | some q =>
    have good := List.find?_some eq
    unfold oriented at good
    exact ⟨q.1,q.2,List.mem_of_find?_eq_some eq,rfl,of_decide_eq_true good⟩
  | none =>
    have no := List.find?_eq_none.mp eq
    rcases edge with left|right
    · obtain ⟨q,mq,hit⟩ := List.mem_map.mp left
      have yes : oriented prev ends owner e q = true := decide_eq_true (.inl (Prod.mk.inj hit))
      exact (no q mq yes).elim
    · obtain ⟨q,mq,hit⟩ := List.mem_map.mp right
      have yes : oriented prev ends owner e q = true := decide_eq_true (.inr (Prod.mk.inj hit))
      exact (no q mq yes).elim

theorem high_selected_edge
    (e : Pick (Vertex prev ends) ℕ)
    (actual : tree (highEdges prev ends xy owner) e.src e.dst)
    (nz : ray (high s Z t j H prev ends us xy owner A' path).coeff
      (high s Z t j H prev ends us xy owner A' path).image e ≠ 0) :
    let g := high s Z t j H prev ends us xy owner A' path
    ∃ u ∈ us, ∃ x y, (x,y) ∈ xy ∧ g.path e = path u x y ∧
      (ray g.coeff g.image e = highDir s Z t j H prev ends owner A' u x y ∨
       ray g.coeff g.image e = -highDir s Z t j H prev ends owner A' u x y) := by
  intro g
  obtain ⟨x,y,mem,eq,orient⟩ := high_edge prev ends xy owner e actual
  have hi : e.row < us.length := by
    by_contra out
    apply nz
    have zero (v : Vertex prev ends) : g.coeff v e.row = 0 :=
      high_zero s Z t j H prev ends us xy owner A' path v e.row out
    change g.coeff e.src e.row • g.image e.dst - g.coeff e.dst e.row • g.image e.src = 0
    rw [zero,zero,zero_smul,zero_smul,sub_self]
  let b : Fin us.length := ⟨e.row,hi⟩
  refine ⟨us.get b,us.get_mem b,x,y,mem,?_,?_⟩
  · change highPath prev ends us xy owner path e = _
    rw [highPath,List.getElem?_eq_getElem hi,eq]
    rfl
  · have dir := high_direction s Z t j H prev ends us xy owner A' path b x y
    change g.coeff (owner x) e.row • g.image (owner y) -
      g.coeff (owner y) e.row • g.image (owner x) = _ at dir
    rw [← dir]
    rcases orient with ⟨eqx,eqy⟩|⟨eqx,eqy⟩
    · left; rw [eqx,eqy]; rfl
    · right; rw [eqx,eqy,neg_sub]; rfl

theorem high_selected [DecidableEq F]
    (e : Pick (Vertex prev ends) ℕ)
    (m : e ∈ ((high s Z t j H prev ends us xy owner A' path).traversal s Z t j H).run.1.picks)
    (nz : ray (high s Z t j H prev ends us xy owner A' path).coeff
      (high s Z t j H prev ends us xy owner A' path).image e ≠ 0) :
    let g := high s Z t j H prev ends us xy owner A' path
    ∃ u ∈ us, ∃ x y, (x,y) ∈ xy ∧ g.path e = path u x y ∧
      (ray g.coeff g.image e = highDir s Z t j H prev ends owner A' u x y ∨
       ray g.coeff g.image e = -highDir s Z t j H prev ends owner A' u x y) := by
  intro g
  have actual : tree (highEdges prev ends xy owner) e.src e.dst :=
    ((g.planned s Z t j H).recovered g.supports).2.2.1 e m
  exact high_selected_edge s Z t j H prev ends us xy owner A' path e actual nz

end

/-- A sparse packet may discard zero entries and replace the complete edge
list by any preserving subgraph. Paths are traced on the original physical
edges, so no uniqueness of their projected endpoints is needed. -/
theorem high_preserves [DecidableEq F]
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j ps H prev)
    (hi : i < l) (us : List I) (xy : List (I × I))
    (owner : I → Vertex prev (bucket s Z t j H prev l i))
    (A' : I → Vertex prev (bucket s Z t j H prev l i) → F)
    (path : I → I → I → List (Records.Pair n r N F))
    (col : ColumnsFor prev (bucket s Z t j H prev l i))
    (edges : EdgesFor prev (bucket s Z t j H prev l i))
    (same : ∀ a (b : ℕ), ((col a)[b]?).getD (0 : F) =
      ((highCol prev (bucket s Z t j H prev l i) us A' a)[b]?).getD 0)
    (pres : Preserves (fun a (b : ℕ) => ((col a)[b]?).getD (0 : F)) (tree edges)
      (tree (highEdges prev (bucket s Z t j H prev l i) xy owner)))
    (restore : ∀ u ∈ us, ∀ x y, (x,y) ∈ xy →
      highDir s Z t j H prev (bucket s Z t j H prev l i) owner A' u x y ≠ 0 →
      Packet.listed s Z t j H prev (i+1) (path u x y) ∧
      Shell.Chain.Band.Two (highDir s Z t j H prev (bucket s Z t j H prev l i) owner A' u x y) ∧
      ∀ β : Packet.Action n r N F,
        β (highDir s Z t j H prev (bucket s Z t j H prev l i) owner A' u x y) ≠ 0 →
        Packet.minor s Z t j ps H prev (i+1) (path u x y) β)
    (detect : ∀ xs, Packet.listed s Z t j H prev (i+1) xs →
      ∀ β, Packet.minor s Z t j ps H prev (i+1) xs β →
      ∃ u ∈ us, ∃ x y, (x,y) ∈ xy ∧
        β (highDir s Z t j H prev (bucket s Z t j H prev l i) owner A' u x y) ≠ 0) :
    (packet s Z t j H prev (bucket s Z t j H prev l i) col edges
      (highPath prev (bucket s Z t j H prev l i) us xy owner path)).Represents
      s Z t j ps H prev (i+1) := by
  let es := bucket s Z t j H prev l i
  let full := high s Z t j H prev es us xy owner A' path
  let g := packet s Z t j H prev es col edges (highPath prev es us xy owner path)
  have showV : Traversal.Displays g.live g.image := packet_displays c cut valid hi _ _ _
  have coeff : g.coeff = full.coeff := funext fun a => funext fun b => same a b
  refine Packet.represents_of_one_way (g := g) (G := tree full.edges) c cut valid
    (Nat.succ_pos _) showV ?_ pres (fun _ _ a => Or.symm a) ?_
  · intro e me nz
    have actual : tree full.edges e.src e.dst :=
      pres.sub _ _ (((g.planned s Z t j H).recovered g.supports).2.2.1 e me)
    rw [coeff] at nz ⊢
    change ray full.coeff full.image e ≠ 0 at nz
    obtain ⟨u,mu,x,y,mxy,ex,eq⟩ :=
      high_selected_edge s Z t j H prev es us xy owner A' path e actual nz
    change Packet.listed s Z t j H prev (i+1) (full.path e) ∧
      Shell.Chain.Band.Two (ray full.coeff full.image e) ∧
      ∀ β : Packet.Action n r N F, β (ray full.coeff full.image e) ≠ 0 →
        Packet.minor s Z t j ps H prev (i+1) (full.path e) β
    rw [ex]
    rcases eq with eq|eq
    · rw [eq] at nz ⊢
      exact restore u mu x y mxy nz
    · rw [eq] at nz ⊢
      obtain ⟨listed,two,pass⟩ := restore u mu x y mxy (neg_ne_zero.mp nz)
      obtain ⟨a,b,q⟩ := two
      refine ⟨listed,⟨a,b,fun z ne => q z (neg_ne_zero.mp ne)⟩,?_⟩
      intro β βnz
      rw [map_neg] at βnz
      exact pass β (neg_ne_zero.mp βnz)
  · intro xs listed β nz
    obtain ⟨u,mu,x,y,mxy,pass⟩ := detect xs listed β nz
    obtain ⟨b,rfl⟩ := List.mem_iff_get.mp mu
    refine ⟨⟨owner x,owner y,b.val⟩,.inl (List.mem_map.mpr ⟨(x,y),mxy,rfl⟩),?_⟩
    rw [coeff]
    exact (congrArg β (high_direction s Z t j H prev es us xy owner A' path b x y)).trans_ne pass

theorem high_represents [DecidableEq F]
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j ps H prev)
    (hi : i < l) (us : List I) (xy : List (I × I))
    (owner : I → Vertex prev (bucket s Z t j H prev l i))
    (A' : I → Vertex prev (bucket s Z t j H prev l i) → F)
    (path : I → I → I → List (Records.Pair n r N F))
    (restore : ∀ u ∈ us, ∀ x y, (x,y) ∈ xy →
      highDir s Z t j H prev (bucket s Z t j H prev l i) owner A' u x y ≠ 0 →
      Packet.listed s Z t j H prev (i+1) (path u x y) ∧
      Shell.Chain.Band.Two (highDir s Z t j H prev (bucket s Z t j H prev l i) owner A' u x y) ∧
      ∀ β : Packet.Action n r N F,
        β (highDir s Z t j H prev (bucket s Z t j H prev l i) owner A' u x y) ≠ 0 →
        Packet.minor s Z t j ps H prev (i+1) (path u x y) β)
    (detect : ∀ xs, Packet.listed s Z t j H prev (i+1) xs →
      ∀ β, Packet.minor s Z t j ps H prev (i+1) xs β →
      ∃ u ∈ us, ∃ x y, (x,y) ∈ xy ∧
        β (highDir s Z t j H prev (bucket s Z t j H prev l i) owner A' u x y) ≠ 0) :
    (high s Z t j H prev (bucket s Z t j H prev l i) us xy owner A' path).Represents
      s Z t j ps H prev (i+1) :=
  high_preserves c cut valid hi us xy owner A' path
    (highCol prev (bucket s Z t j H prev l i) us A')
    (highEdges prev (bucket s Z t j H prev l i) xy owner) (fun _ _ => rfl)
    ⟨fun _ _ a => a,fun _ a => a,fun _ _ a => a⟩ restore detect

end UMP.HI.PhaseLink.Reduced.Static.Visible
