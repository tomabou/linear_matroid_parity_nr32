import UMP.HIWallAnchor
import UMP.HIWallTestFull

/-!
# Simultaneously hiding child tips in a parent probe

Projection affects the final printed coordinates only. Off-diagonal
terms admit both physical endpoints whenever their contribution is
nonzero. The diagonal vanishes by alternation, including in characteristic
two. No nonzero determinant is required in this argument.
-/

namespace UMP.HI.PhaseLink.Reduced.Named
open UMP.Shell.Contact UMP.Shell.Border Finset Matrix Face.Stair

variable {V F I W J : Type} [DecidableEq V] [Field F]
    {U : Finset V} {base : V → Bool} {g : Gate V} {l : List (Gate V)}
    {A : V → V → F}

theorem read_mask (sh : V → Bool) (x : V ⊕ V) :
    read U base g l A sh x = if sh (Sum.elim id id x) then
      read U base g l A (fun _ => true) x else 0 := by
  classical
  by_cases a : ∀ q ∈ l, balance U base q
  case neg => simp [read,a]
  by_cases b : balance U base g
  case neg => simp [read,b]
  simp only [read,ite_eq_left a,dite_eq_left b,scatter]
  have dist (f : Option ↥(inside U g.H base (!g.b)) → F) :
      (if sh (Sum.elim id id x) then ∑ i, f i else 0) =
        ∑ i, if sh (Sum.elim id id x) then f i else 0 := by
    cases sh (Sum.elim id id x) <;> simp
  rw [dist]
  apply sum_congr rfl
  intro i _
  by_cases eq : x = (tag g.b ∘ large U base g b) i
  · rw [eq]
    have name (z : V) : Sum.elim id id (tag g.b z) = z := by cases g.b <;> rfl
    simp only [ite_true,Function.comp_apply,name,Shell.Border.visible,Shell.Border.project,keep]
    by_cases yes : sh (large U base g b i) = true <;> simp [yes]
  · simp only [ite_eq_right eq,ite_self]

theorem read_name {sh : V → Bool} {x : V ⊕ V}
    (nz : read U base g l A sh x ≠ 0) : Sum.elim id id x ∈ g.H := by
  obtain ⟨z,m,rfl,_⟩ := read_support _ _ _ _ _ _ nz
  have e : Sum.elim id id (tag g.b z) = z := by cases g.b <;> rfl
  exact e.symm ▸ (mem_inter.mp (mem_filter.mp m).1).2

variable [Fintype W]

theorem pull_project {X : Matrix W W F} (alt : Alt X) {R B : Matrix W J F}
    (mask : J → W → Bool)
    (value : ∀ j x, B x j = if mask j x then R x j else 0)
    (keep : ∀ i j, i ≠ j → ∀ x y, R x i ≠ 0 → R y j ≠ 0 → X x y ≠ 0 → mask i x = true ∧ mask j y = true) :
    Wall.pull X B = Wall.pull X R := by
  classical
  ext i j
  rw [Wall.entry,Wall.entry]
  by_cases eq : i = j
  · rw [eq,alt,alt]
  simp only [dotProduct,mulVec,Finset.mul_sum,Matrix.col_apply]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [value,value]
  by_cases a : R x i = 0
  · simp [a]
  by_cases b : R y j = 0
  · simp [b]
  by_cases h : X x y = 0
  · simp [h]
  obtain ⟨l,r⟩ := keep i j eq x y a b h
  rw [ite_eq_left l,ite_eq_left r]


variable [Fintype I] [DecidableEq I] [Fintype V]
    (h : balance U base g) (G : I → Gate V) (l : List (Gate V))
    (A : V → V → F) (sh : I → V → Bool) (showAt : V → Bool)
    (β : (V ⊕ V → F) →ₗ[F] F)

noncomputable def maskedChild (i : I) :=
  read U base (G i) (Cuts.below (G i) l) A (sh i)

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem outside_address (u : Outside h G) {x} (eq : address h u.val = some x) (i : I) :
    Sum.elim id id x ∉ (G i).H := by
  have no := u.property i
  rcases u with ⟨k|(_|k),_⟩ <;>
    simp only [address,Sum.elim_inl,Sum.elim_inr,rowName,colName,Option.map_some,Option.map_none,
      Function.comp_apply,lift_mem] at eq no
  · rw [← Option.some.inj eq]
    cases b : g.b <;> exact no
  · contradiction
  · rw [← Option.some.inj eq]
    have name (z : V) (b : Bool) : Sum.elim id id (tag b z) = z := by cases b <;> rfl
    rw [name]
    exact no

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem panel_outside
    (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (i : I) (j : I ⊕ Outside h G) (ne : Sum.inl i ≠ j)
    (y : V ⊕ V) (nz : panel h G (trueChild U base G l A) (some y) j ≠ 0) :
    Sum.elim id id y ∉ (G i).H := by
  cases j with
  | inl j =>
    have q : trueChild U base G l A j y ≠ 0 := nz
    exact fun mem => disjoint_left.mp (sep i j (fun eq => ne (congrArg Sum.inl eq))) mem
      (read_name q)
  | inr e =>
    have eq : address h e.val = some y := by
      by_contra no
      exact nz (by simp [panel,Ne.symm no])
    exact outside_address h G e eq i

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem panel_accept
    (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (probe : ∀ i x, x ∈ (G i).H → showAt x = true → sh i x = true)
    (conf : ∀ i x, x ∈ (G i).H → ∀ y ∉ (G i).H, Adj A x y → sh i x = true)
    (i : I) (j : I ⊕ Outside h G) (ne : Sum.inl i ≠ j)
    (x : V ⊕ V) (y : Option (V ⊕ V))
    (mx : panel h G (trueChild U base G l A) (some x) (.inl i) ≠ 0)
    (my : panel h G (trueChild U base G l A) y j ≠ 0)
    (hit : full A showAt β g.b (some x) y ≠ 0) :
    sh i (Sum.elim id id x) = true := by
  have mem := read_name (show trueChild U base G l A i x ≠ 0 from mx)
  cases y with
  | none =>
    apply probe i _ mem
    by_contra no
    exact hit (by simp [full,probeAt,no])
  | some y =>
    apply conf i _ mem _ (panel_outside h G l A sep i j ne y my)
    rcases x with x|x <;> rcases y with y|y <;> simp [full,Cuts.alt] at hit
    · exact .inl hit
    · exact .inr hit

omit [Fintype I] [DecidableEq I] in
theorem panel_mask
    (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H)
    (probe : ∀ i x, x ∈ (G i).H → showAt x = true → sh i x = true)
    (conf : ∀ i x, x ∈ (G i).H → ∀ y ∉ (G i).H, Adj A x y → sh i x = true) :
    full_test h A showAt β G (maskedChild (U := U) (base := base) G l A sh) =
      full_test h A showAt β G (trueChild U base G l A) := by
  let mask : I ⊕ Outside h G → Option (V ⊕ V) → Bool := fun j x =>
    j.elim (fun i => x.elim true (fun z => sh i (Sum.elim id id z))) (fun _ => true)
  apply pull_project (full_alt A showAt β g.b) mask
  · rintro (i|u) (_|x)
    · rfl
    · exact read_mask (sh i) x
    · rfl
    · rfl
  let R := panel h G (trueChild U base G l A)
  have one (i j : I ⊕ Outside h G) (ne : i ≠ j) (x y : Option (V ⊕ V))
      (a : R x i ≠ 0) (b : R y j ≠ 0) (edge : full A showAt β g.b x y ≠ 0) : mask i x = true := by
    rcases i with i|e
    · cases x with
      | none => rfl
      | some x => exact panel_accept h G l A sh showAt β sep probe conf i j ne x y a b edge
    · rfl
  intro i j ne x y a b edge
  refine ⟨one i j ne x y a b edge,one j i (Ne.symm ne) y x b a ?_⟩
  have flip : full A showAt β g.b x y = -full A showAt β g.b y x := by
    cases x <;> cases y <;> simp [full]
    exact Cuts.flip _ _ _
  exact fun zero => edge (by rw [flip,zero,neg_zero])

end UMP.HI.PhaseLink.Reduced.Named

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Augment Peel Reverse
open UMP.Shell.Contact UMP.Shell.Border

variable {F I : Type} [Field F] {n r N j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {U : Finset (Node n r N)} {base : Node n r N → Bool} {g : Gate (Node n r N)}

omit [Field F] in
theorem visibleLocal_mono {H C : Finset (Node n r N)} (sub : C ⊆ H) (x : Node n r N)
    (eq : visibleLocal s Z t j H x = true) : visibleLocal s Z t j C x = true :=
  visibleLocal_iff.mpr fun p mp hx bud => visibleLocal_iff.mp eq p mp hx (sub bud)

/-- Remove the hidden coordinates of every child simultaneously. The
parent has already placed its own admission predicate on the probe. -/
theorem Contacts.panel_mask (c : Contacts h t j ps) (bal : Named.balance U base g)
    (G : I → Gate (Node n r N)) (l : List (Gate (Node n r N)))
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F)
    (sub : ∀ i, (G i).H ⊆ g.H)
    (mem : ∀ i, (G i).H ∈ cuts s Z t j)
    (sep : ∀ i j, i ≠ j → Disjoint (G i).H (G j).H) :
    let T := tightTable s Z t j ps
    let test := fun z => g.eligible z && visibleLocal s Z t j g.H z
    Named.full_test bal T test β G (Named.maskedChild (U := U) (base := base) G l T
      (fun i => visibleLocal s Z t j (G i).H)) =
      Named.full_test bal T test β G (Named.trueChild U base G l T) :=
  Named.panel_mask bal G l _ _ _ β sep
    (fun i x _ seen => visibleLocal_mono (sub i) x (Bool.and_eq_true_iff.mp seen).2)
    (fun i => c.local_isolated (mem i))

end UMP.HI.PhaseLink.Reduced
