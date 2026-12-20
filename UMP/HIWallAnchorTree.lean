import UMP.HIWallAnchorProbe
import UMP.HIWallAnchorChain
import UMP.HIWallTestTree

/-! # Removing an idle child from an actual printed panel -/
namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open UMP.Shell.Contact UMP.Shell.Border Face.Stair
open Matrix Sum Shell.Chain.Anchor
set_option synthInstance.maxSize 8192

section
variable {F V I : Type} [DecidableEq V] [Field F]
    {U : Finset V} {base : V → Bool} {g : Gate V} {G : I → Gate V}
    (a : Named.balance U base g)

theorem Named.outside_slot (x : V) (hx : x ∈ U ∩ g.H) (out : ∀ i, x ∉ (G i).H) :
    ∃ e : Named.Outside a G, Named.address a e.val = some (Named.tag (base x) x) := by
  by_cases eq : base x = g.b
  · let z : ↥(inside U g.H base g.b) := ⟨x,mem_filter.mpr ⟨hx,eq⟩⟩
    obtain ⟨k,m⟩ := (Named.idx U base g a).surjective z
    refine ⟨⟨inl k,?_⟩,?_⟩
    · intro i
      simpa [rowName,large,m,z] using out i
    · simp [address,rowName,large,eq,m,z]
  · have ne := Bool.eq_not_of_ne eq
    let z : ↥(inside U g.H base (!g.b)) := ⟨x,mem_filter.mpr ⟨hx,ne⟩⟩
    refine ⟨⟨inr (some z),?_⟩,?_⟩
    · intro i
      simpa [colName,z] using out i
    · simp [address,colName,ne,z]

theorem Named.outside_tag (e : Named.Outside a G) {y}
    (hy : Named.address a e.val = some y) :
    y = Named.tag (base (Sum.elim id id y)) (Sum.elim id id y) := by
  have name (b : Bool) (x : V) : Sum.elim id id (Named.tag b x) = x := by cases b <;> rfl
  rcases e with ⟨i|(_|i),_⟩
  · have eq : Named.tag g.b (Named.large U base g a i) = y := Option.some.inj hy
    have side : base (Named.large U base g a i) = g.b :=
      (mem_filter.mp (Named.idx U base g a i).property).2
    rw [← eq,name,side]
  · contradiction
  · have eq : Named.tag (!g.b) i.val = y := Option.some.inj hy
    have side := (mem_filter.mp i.property).2
    rw [← eq,name,side]

end

variable {F : Type} [Field F] {n r N j : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)}
    {t : State (Node n r N) F} {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Finset (Node n r N)} {e p : Node n r N × Node n r N}

theorem Source.wallKids_child (src : Source h t j ps) (m : H ∈ cuts s Z t j) :
    C ∈ wallKids s Z t j H ↔ Child ((setup s Z N).frozen t j).positivePart H C := by
  constructor
  · intro mc
    obtain ⟨hc,sub,ne⟩ := kid_data ⟨C,mc⟩
    change C ∈ cuts s Z t j at hc
    change C ⊆ H at sub
    refine ⟨hc,Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩,?_⟩
    intro J mj cj
    obtain ⟨_,_,u,_⟩ := src.dummy_labels.1 C hc
    by_contra no
    have jh := (src.lam H m J mj _ (sub u) (cj.1 u)).resolve_left no
    have eq : C = J := (mem_filter.mp mc).2 J (mem_filter.mpr ⟨mj,jh,
      fun eq => no eq.symm.subset⟩) cj.1
    exact cj.2 eq.symm.subset
  · intro child
    have sub := Finset.ssubset_iff_subset_ne.mp child.2.1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨child.1,sub⟩,?_⟩
    intro J mj cj
    obtain ⟨j,jh,nj⟩ := mem_filter.mp mj
    by_contra ne
    exact nj (Subset.antisymm jh (child.2.2 J j (Finset.ssubset_iff_subset_ne.mpr ⟨cj,ne⟩)))

abbrev ProbeSlot (a : Named.balance (region s Z t j v) (setup s Z N).base (gate s Z t j v H)) :=
  Named.Outside a (kidGate s Z t j v H)

theorem Contacts.bud_slot (c : Contacts h t j ps)
    (a : Named.balance (region s Z t j v) (setup s Z N).base (gate s Z t j v H))
    (m : H ∈ cuts s Z t j) (par : Split (keptPairs s Z t j) H e)
    (i : ↥(wallKids s Z t j H)) (sp : Split (keptPairs s Z t j) i.val p) (ne : p ≠ e) :
    ∃! w : ProbeSlot a, Named.address a w.val = some (tagged s Z p.2) := by
  have parent := (c.src.wallKids_child m).mp i.property
  obtain ⟨inside,direct,_⟩ := c.reduced_external_buds.ordinary_position m parent par sp ne
  have mem : p.2 ∈ region s Z t j v := by
    rw [region,mem_band]
    exact .inr ⟨p,sp.1,.inr rfl⟩
  obtain ⟨w,eq⟩ := Named.outside_slot (G := kidGate s Z t j v H) a p.2
    (mem_inter.mpr ⟨mem,inside⟩) (fun k => direct _ ((c.src.wallKids_child m).mp k.property))
  exact ⟨w,eq,fun _ hw => Subtype.ext (Named.address_inj a (hw.trans eq.symm))⟩

variable (a : Named.balance (region s Z t j v) (setup s Z N).base (gate s Z t j v H))
    (Q : ↥(wallKids s Z t j H) → UMP.Selection n)

theorem Contacts.panel_away (c : Contacts h t j ps)
    (m : H ∈ cuts s Z t j) (par : Split (keptPairs s Z t j) H e)
    (i : ↥(wallKids s Z t j H)) (sp : Split (keptPairs s Z t j) i.val p) (ne : p ≠ e)
    (w : ProbeSlot a) (eq : Named.address a w.val = some (tagged s Z p.2)) :
    let W := Named.panel a (kidGate s Z t j v H) (fun k => wallColumn s Z t j ps k.val (Q k))
    ∀ x k, k ≠ inl i → k ≠ inr w → W (some x) k ≠ 0 →
      Sum.elim id id x ∉ i.val ∧ Sum.elim id id x ≠ p.2 := by
  intro W x k ni nw nz
  rcases k with k|k
  · have z := Named.read_name (show wallColumn s Z t j ps k.val (Q k) x ≠ 0 from nz)
    have parent := (c.src.wallKids_child m).mp i.property
    have direct := (c.reduced_external_buds.ordinary_position m parent par sp ne).2.1
    exact ⟨disjoint_left.mp (c.src.kid_disjoint k i (fun h => ni (congrArg inl h))) z,
      fun same => direct _ ((c.src.wallKids_child m).mp k.property) (same ▸ z)⟩
  · have site : Named.address a k.val = some x := by
      by_contra bad
      exact nz (by simp [W,Named.panel,Ne.symm bad])
    refine ⟨Named.outside_address a (kidGate s Z t j v H) k site i,?_⟩
    intro same
    have named := Named.outside_tag a k site
    rw [same] at named
    have sameSlot : k = w := Subtype.ext (Named.address_inj a
      (site.trans ((congrArg some named).trans eq.symm)))
    exact nw (congrArg inr sameSlot)

section
variable {K W : Type} [DecidableEq K] [Fintype K] [DecidableEq W] [Fintype W]

def withoutTwo (M : Matrix K K F) (i w : K) :=
  (M.submatrix (Subtype.val : Other i w → K) Subtype.val).det

theorem pair_probe (X : Matrix W W F) (S : Matrix W K F) {i w : K} (ne : i ≠ w)
    {tip : W → F} {bud : W}
    (lft : S.col i = tip) (rgt : S.col w = Pi.single bud 1)
    (del : let R := S.submatrix id (Subtype.val : Other i w → K)
      (Wall.pull X (withIdle tip bud R)).det ≠ 0 ↔ (Wall.pull X R).det ≠ 0) :
    (Wall.pull X S).det ≠ 0 ↔ withoutTwo (Wall.pull X S) i w ≠ 0 := by
  let R := S.submatrix id (Subtype.val : Other i w → K)
  let d := (Equiv.sumAssoc Unit Unit (Other i w)).symm.trans
    (Equiv.ofBijective _ (order_bij ne))
  have layout : S.submatrix id d = withIdle tip bud R := by
    ext x y
    rcases y with _|_|y
    · exact congrFun lft x
    · exact congrFun rgt x
    · rfl
  have perm : (Wall.pull X S).submatrix d d = Wall.pull X (S.submatrix id d) := by ext; rfl
  rw [← det_submatrix_equiv_self d (Wall.pull X S),perm,layout]
  exact del

end

/-- The slot and separation are derived for the concrete panel in
`Contacts.child_probe`. Other child choices may already have changed. -/
theorem Contacts.delete_idle_kid (c : Contacts h t j ps)
    (m : H ∈ cuts s Z t j) (par : Split (keptPairs s Z t j) H e)
    (i : ↥(wallKids s Z t j H)) (sp : Split (keptPairs s Z t j) i.val p) (ne : p ≠ e)
    (idle : Q i = ∅) (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
    let g := gate s Z t j v H
    let showAt := fun z => g.eligible z && visibleLocal s Z t j H z
    let M := Named.full_test a (tightTable s Z t j ps) showAt β (kidGate s Z t j v H)
      (fun k => wallColumn s Z t j ps k.val (Q k))
    ∃ w : ProbeSlot a, Named.address a w.val = some (tagged s Z p.2) ∧
      (M.det ≠ 0 ↔ withoutTwo M (inl i) (inr w) ≠ 0) := by
  intro g showAt M
  obtain ⟨w,eq,_⟩ := c.bud_slot a m par i sp ne
  refine ⟨w,eq,?_⟩
  let W := Named.panel a (kidGate s Z t j v H) (fun k => wallColumn s Z t j ps k.val (Q k))
  let X := Named.full (tightTable s Z t j ps) showAt β g.b
  have left : W.col (inl i) = Named.pad _ F (wallColumn s Z t j ps i.val ∅) := by
    change Named.pad _ F (wallColumn s Z t j ps i.val (Q i)) = _
    rw [idle]
  have right : W.col (inr w) = Pi.single (some (tagged s Z p.2)) 1 := by
    funext x
    change (if x = Named.address a w.val then (1:F) else 0) = _
    simp [eq,Pi.single_apply]
  apply pair_probe X W (by simp) left right
  intro R
  have away := c.panel_away a Q m par i sp ne w eq
  exact c.ordinary_delete m par ((c.src.wallKids_child m).mp i.property) sp ne R
    (fun x k => away x k.val k.property.1 k.property.2) g.eligible g.b β

end UMP.HI.PhaseLink.Reduced
