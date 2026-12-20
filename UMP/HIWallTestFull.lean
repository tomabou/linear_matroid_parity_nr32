import UMP.HIWallTestChild
import UMP.HIWallTestPort
import UMP.HIShellWires

/-! # Lift a probe to the full space before changing a child

A replacement can use names missing from the original support. Keeping
only the original rectangle during replacement would truncate those
names. The embedding below is performed *before* applying the port lemma.
The distinguished name none is a test position, never a child vertex.
-/
namespace UMP.HI.PhaseLink.Reduced.Named

open UMP.Shell.Contact UMP.Shell.Border Finset Matrix Face.Stair

variable {V F I : Type} [DecidableEq V] [Field F]
    {U : Finset V} {base : V → Bool} {g : Gate V} (h : balance U base g)
    (A : V → V → F) (showAt : V → Bool) (β : (V ⊕ V → F) →ₗ[F] F)

def probeAt (b : Bool) (x : V ⊕ V) : F :=
  if Cuts.side x = b ∧ showAt (Sum.elim id id x) then β (Pi.single x 1) else 0

def full (b : Bool) : Matrix (Option (V ⊕ V)) (Option (V ⊕ V)) F := Matrix.of fun
  | some x, some y => Cuts.alt (Matrix.of A) x y
  | some x, none => probeAt showAt β b x
  | none, some y => -probeAt showAt β b y
  | none, none => 0

private theorem skew (b : Bool) (x y : Option (V ⊕ V)) :
    full A showAt β b x y = -full A showAt β b y x := by
  cases x <;> cases y <;> simp [full]
  exact Cuts.flip _ _ _

variable [Fintype V]

theorem full_alt (b : Bool) : Alt (full A showAt β b) := by
  have diag (x : Option (V ⊕ V)) : full A showAt β b x x = 0 := by
    rcases x with _|(_|_) <;> simp [full,Cuts.alt]
  intro v
  simp only [dotProduct,mulVec,Finset.mul_sum]
  rw [← sum_product']
  refine sum_involution (fun ij _ => Prod.swap ij) ?_ ?_ (by simp) (by simp)
  · rintro ⟨i,j⟩ _
    dsimp
    rw [skew A showAt β b i j]
    ring
  · rintro ⟨i,j⟩ _ nz e
    have s : j = i := congrArg Prod.fst e
    simp [s,diag] at nz

omit [Fintype V] in
theorem full_sub :
    (full A showAt β g.b).submatrix (address h) (address h) =
      Cuts.alt (matrix U base g [] A showAt β h) := by
  ext x y
  rcases x with i|(_|i) <;> rcases y with k|(_|k) <;>
    by_cases b : g.b = true <;>
    simp [address,rowName,colName,tag,full,probeAt,Cuts.side,Cuts.alt,matrix,
      Shell.Border.probe,complete,project,keep,Cuts.mark_true,Cuts.passes,rect,Gate.mask,b]

def pad (V F : Type) [Field F] : (V ⊕ V → F) →ₗ[F] (Option (V ⊕ V) → F) where
  toFun w x := x.elim 0 w
  map_add' := by intro v w; funext x; cases x <;> simp
  map_smul' := by intro c v; funext x; cases x <;> simp

noncomputable def insertSlots (F : Type) [Field F] :
    Matrix (Option (V ⊕ V)) (Slot U base g ⊕ Slot U base g) F :=
  Matrix.of fun y i => if y = address h i then 1 else 0

theorem insert_full :
    (insertSlots h F)ᵀ * full A showAt β g.b * insertSlots h F =
      Cuts.alt (matrix U base g [] A showAt β h) := by
  rw [← full_sub]
  ext
  simp [mul_apply,insertSlots]

omit [Fintype V] in
theorem present {q : Gate V} (sub : q.H ⊆ g.H) (m : List (Gate V))
    {y : V ⊕ V} (nz : read U base q m A showAt y ≠ 0) :
    ∃ i, address h i = some y := by
  obtain ⟨x,hx,rfl,_⟩ := read_support _ _ _ _ _ _ nz
  have p : x ∈ inside U g.H base q.b :=
    filter_subset_filter _ (inter_subset_inter (Subset.refl U) sub) hx
  by_cases b : q.b = g.b
  · rw [b] at p ⊢
    obtain ⟨i,e⟩ := (idx U base g h).surjective ⟨x,p⟩
    exact ⟨.inl i,by simp [address,rowName,large,e]⟩
  · have b' : q.b = !g.b := by cases e : q.b <;> cases d : g.b <;> simp [e,d] at b ⊢
    rw [b'] at p ⊢
    exact ⟨.inr (some ⟨x,p⟩),rfl⟩

omit [Fintype V] in
theorem insert_pad {w : V ⊕ V → F} (supports : ∀ y, w y ≠ 0 → ∃ i, address h i = some y) :
    insertSlots h F *ᵥ (wire h F w) = pad V F w := by
  funext y
  by_cases hit : ∃ i, address h i = y
  · obtain ⟨i,rfl⟩ := hit
    have p (k) : address h i = address h k ↔ i = k := (address_inj h).eq_iff
    simp [mulVec,dotProduct,insertSlots,p,wire,pad]
  · have z (k) : y ≠ address h k := fun e => hit ⟨k,e.symm⟩
    have r : pad V F w y = 0 := by
      cases y with
      | none => rfl
      | some x => exact of_not_not fun ne => hit (supports x ne)
    simp [mulVec,dotProduct,insertSlots,z,r]

variable [Fintype I] [DecidableEq I] (G : I → Gate V) (l : List (Gate V))

abbrev Outside := Cuts.Ext (lift g.b ∘ G) (rowName U base g h) (colName U base g)

/-- Columns in the ambient space. The right-hand summand of the index
type includes the single test slot as well as all uncovered real slots. -/
noncomputable def panel (w : I → V ⊕ V → F) :
    Matrix (Option (V ⊕ V)) (I ⊕ Outside h G) F :=
  Matrix.of fun x => Sum.elim (fun i => pad V F (w i) x)
    (fun e => if x = address h e.val then 1 else 0)

noncomputable def trueChild (U : Finset V) (base : V → Bool)
    (G : I → Gate V) (l : List (Gate V)) (A : V → V → F) (i : I) :=
  read U base (G i) (Cuts.below (G i) l) A (fun _ => true)

noncomputable def full_test (w : I → V ⊕ V → F) :=
  Wall.pull (full A showAt β g.b) (panel h G w)

theorem contracted_iff
    (sub : ∀ q ∈ l, q.H ⊆ g.H) (mem : ∀ i, G i ∈ l)
    (bal : ∀ q ∈ l, balance U base q) :
    (contracted U base g l A showAt β G h).det ≠ 0 ↔
      (full_test h A showAt β G (trueChild U base G l A)).det ≠ 0 := by
  let R := Cuts.report (lift g.b ∘ G) (rowName U base g h) (colName U base g)
    (l.map (lift g.b)) (matrix U base g [] A showAt β h) (fun _ => true)
  let T := panel h G (trueChild U base G l A)
  let S := insertSlots h F
  let X := full A showAt β g.b
  have eq : contracted U base g l A showAt β G h = (S * R)ᵀ * X * (S * R) := by
    have e := insert_full h A showAt β
    change Rᵀ * _ * R = _
    rw [transpose_mul,Matrix.mul_assoc Rᵀ Sᵀ,← Matrix.mul_assoc,
      Matrix.mul_assoc Rᵀ (Sᵀ * X)]
    rw [show Sᵀ * X * S = _ from e]
  rw [eq]
  apply Wires.transport X _ T (Equiv.refl _)
  intro i
  cases i with
  | inl i =>
    obtain ⟨c,hc⟩ := child_column h G l A showAt β sub i (mem i) bal
    refine ⟨c,?_⟩
    have val : R.col (.inl i) = (c : F) • wire h F (trueChild U base G l A i) := hc
    change S *ᵥ R.col (.inl i) = (c : F) • pad V F (trueChild U base G l A i)
    have leg : ∀ y, trueChild U base G l A i y ≠ 0 → ∃ j, address h j = some y :=
      fun _ => present h A (fun _ => true) (sub _ (mem i)) _
    rw [val,mulVec_smul,insert_pad h leg]
  | inr e =>
    refine ⟨1,?_⟩
    funext y
    simp [R,S,T,mul_apply,insertSlots,panel,Cuts.report]

end UMP.HI.PhaseLink.Reduced.Named
