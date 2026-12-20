import UMP.ShellStaticGlue
import UMP.HIShellIndexForest

/-!
# A sufficient matrix criterion for the two algebraic fields of Forest.Sound

For each selected support the evidence is the old rectangular block, level
lists, ordinary nonzero interior determinant and direct owners of real IDs.
For arbitrary supports the case analysis only has to locate a chart and
an incoming prefix in the previously constructed span. No signed expansion
or coefficient vector is supplied as input.
-/
namespace UMP.Shell.Static
open Fold Matrix Sum
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

abbrev ChartIndex (m k : ℕ) := (Fin m ⊕ Unit) ⊕ Fin k

structure Chart (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  low : Entry F V
  k : ℕ
  N : Matrix (ChartIndex low.size k) (ChartIndex low.size k) F
  D : ℕ
  j : ℕ
  out : Fin low.size ⊕ Unit → ℕ
  inn : Fin k → ℕ
  outer : ∀ i, out i < j ∨ D-j < out i
  inner : ∀ i, j ≤ inn i ∧ inn i ≤ D-j
  tight : ∀ i t, N (inl i) (inr t) ≠ 0 → out i + inn t = D

namespace Chart
variable (t : Chart F V)
def core : Matrix (Fin t.k) (Fin t.k) F := t.N.submatrix inr inr

def contacts (a b : V →ₗ[F] F) : Prop :=
  ∀ i l, t.N (inl i) (inl (inl l)) =
    fork t.low.M t.low.r (Fold.probe t.low.e a) (Fold.probe t.low.e b) 0 0 i (inl l)

variable {E : Type} [AddCommGroup E] [Module F E]

/-- Only the kernel of the external probe is compared. -/
def displays (x y w : E) : Prop :=
  ∀ z : E →ₗ[F] F, z w = 0 ↔ z (raw t.low.r x y t.N) = 0

theorem displays_order (x y : E) {L : Type} [Fintype L] [DecidableEq L]
    (rows cols : ChartIndex t.low.size t.k ≃ L) :
    t.displays x y (((project (F := F) (Fin t.k) t.low.r x y).comp (readBack cols))
      (Restore.slotCofactor (t.Nᵀ.reindex rows cols) (rows (inl (inr ()))))) := by
  obtain ⟨d,hd,e⟩ := slot_orientation t.Nᵀ (inl (inr ())) rows cols
    (project (Fin t.k) t.low.r x y)
  intro z
  rw [raw,e,map_smul,smul_eq_mul,mul_eq_zero,or_iff_right hd]

theorem projective {a b : V →ₗ[F] F} {x y w : E}
    (h : t.contacts a b) (rep : t.displays x y w) :
    ∃ c : Fˣ, w = (↑c * t.core.det : F) • turn a b x y t.low.read := by
  obtain ⟨c,hc⟩ := ray_of_all_tests (F := F) w _ rep
  refine ⟨c,?_⟩
  rw [hc,raw_eq t.low.M t.low.r t.low.e a b x y t.N t.D t.j t.out t.inn
    t.outer t.inner t.tight h,mul_smul]
  rfl

end Chart
end UMP.Shell.Static

namespace UMP.HI.Face.Stair.Layout.Forest
open Shell Shell.Static Shell.Fold Shell.TreeBasis
variable {F W X V : Type} [Field F] [DecidableEq W] [AddCommGroup V] [Module F V] {n : ℕ}

/-- Witness on real pair IDs. The two permutation inventories are the
displayed levels of the low block and inner square, not matchings. -/
structure LayoutAt (t : Chart F V) (W : Type) (U R : Selection n) (j : ℕ) where
  p : ℕ
  left : Gate t.D W
  right : Gate t.D W
  height : t.D - right.t = p + j
  low : List (Gate t.D W)
  mid : List (Gate t.D W)
  L : List (Fin t.low.size)
  nd : (t.low.r :: L).Nodup
  full : ∀ i, i ∈ t.low.r :: L
  row : Fin t.low.size → ℕ
  col : Fin t.low.size → ℕ
  levels : ([p] ++ low.flatMap Gate.ends).Perm ((t.low.r :: L).map col ++ L.map row)
  tight : ∀ i k, i ≠ t.low.r → t.low.M i k ≠ 0 → col k + row i = t.D
  terminal : ∀ i, t.low.e (Pi.single i 1) ≠ 0 → col i = left.t
  u : Fin t.k → ℕ
  interior : (left.u :: right.u :: mid.flatMap Gate.ends).Perm
    ((List.finRange t.k).map t.inn ++ (List.finRange t.k).map u)
  pair : ∀ i k, t.core i k ≠ 0 → t.inn k + u i = t.D
  ceiling : ∀ i ∈ low, i.t + i.u ≤ t.D
  later : ∀ i ∈ right :: mid, left.t ≤ i.t
  ids : Gate t.D W → List (Fin n)
  owner : Fin n → ℕ
  width : ∀ i ∈ low ++ left :: right :: mid, (ids i).length = i.u - i.t
  tag : ∀ i ∈ low ++ left :: right :: mid, ∀ b ∈ ids i, owner b = i.t
  inside : ∀ i ∈ low ++ left :: right :: mid, ∀ b ∈ ids i, b ∈ U
  nf : (low.flatMap ids).Nodup
  ni : ((left :: right :: mid).flatMap ids).Nodup
  decode : R = ((low ++ left :: right :: mid).flatMap ids).toFinset

omit [DecidableEq W] in
theorem LayoutAt.valid {t : Chart F V} {U R : Selection n} {j : ℕ}
    (h : LayoutAt t W U R j) (hi : t.core.det ≠ 0) (hn : t.low.read ≠ 0) :
    R ⊆ U ∧ R.card = j := by
  have pre := slot_matched t.low.M t.low.r t.low.e hn h.L h.nd h.full h.row h.col
    h.levels h.tight h.terminal
  have edge := inner_matched (e := h.left) (g := h.right) t.core hi (List.finRange t.k)
    (List.nodup_finRange _) (List.mem_finRange) h.u t.inn h.interior h.pair
  obtain ⟨_,count⟩ := glued_real (e := h.left) (g := h.right) pre edge h.ceiling h.later
    h.ids h.owner h.width h.tag h.nf h.ni
  rw [h.decode]
  constructor
  · intro b hb
    obtain ⟨i,hi,bi⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hb)
    exact h.inside i hi b bi
  · exact Nat.add_left_cancel (count.trans h.height)

variable (a : Forest W X F n)

/-- Edgewise lower rows may be measured differently for different edges.
A contact at the opposite end of a missing output coordinate is irrelevant. -/
structure Columns (a : Forest W X F n) (V : Type) [AddCommGroup V] [Module F V] where
  lower : W → W → X → V
  left : W → W → V →ₗ[F] F
  right : W → W → V →ₗ[F] F
  atLeft : ∀ i j k, a.live j = true → left i j (lower i j k) = a.coeff i k
  atRight : ∀ i j k, a.live i = true → right i j (lower i j k) = a.coeff j k

variable {a} (c : Columns a V)

def Columns.eval (i j : W) := turn (c.left i j) (c.right i j)
    (axis F a.live i) (axis F a.live j)

theorem Columns.row (i j : W) (k : X) :
    c.eval i j (c.lower i j k) = a.dir ⟨i,j,k⟩ := by
  simp only [Columns.eval,turn,LinearMap.sub_apply,LinearMap.smulRight_apply,dir,ray]
  congr 1
  · cases hj : a.live j with
    | true => rw [c.atLeft i j k hj]
    | false => simp [axis,hj]
  · cases hi : a.live i with
    | true => rw [c.atRight i j k hi]
    | false => simp [axis,hi]


variable {x : Selection n → W → F} {U : Selection n} {j : ℕ}

/-- Local inputs attached to a retained pair of terminals. In particular
there is no assumption on the value of the signed joined vector. -/
def Columns.selected (x : Selection n → W → F) (U : Selection n) (j : ℕ)
    (p : Pick W X) : Prop :=
  ∃ t : Chart F V, Nonempty (LayoutAt t W U (a.decode p) j) ∧
    t.core.det ≠ 0 ∧ t.contacts (c.left p.src p.dst) (c.right p.src p.dst) ∧
    (∃ d : Fˣ, t.low.read = d • c.lower p.src p.dst p.row) ∧
    t.displays (axis F a.live p.src) (axis F a.live p.dst) (x (a.decode p))

theorem Columns.real {p : Pick W X} (h : c.selected x U j p) (nz : a.dir p ≠ 0) :
    a.decode p ⊆ U ∧ (a.decode p).card = j ∧
    ∃ u : Fˣ, x (a.decode p) = u • a.dir p := by
  obtain ⟨t,⟨layout⟩,hd,old,⟨d,read⟩,disp⟩ := h
  have row := c.row p.src p.dst p.row
  have hn : c.lower p.src p.dst p.row ≠ 0 := by
    intro e
    rw [e,map_zero] at row
    exact nz row.symm
  have nz' : t.low.read ≠ 0 := by
    rw [read]
    exact smul_ne_zero (Units.ne_zero d) hn
  obtain ⟨sub,len⟩ := layout.valid hd nz'
  obtain ⟨u,eq⟩ := t.projective old disp
  refine ⟨sub,len,⟨u * Units.mk0 _ hd * d,?_⟩⟩
  change x (a.decode p) = (↑u * t.core.det * ↑d : F) • a.dir p
  change x (a.decode p) = (↑u * t.core.det : F) • c.eval p.src p.dst t.low.read at eq
  rw [eq,read]
  change (↑u * t.core.det : F) • c.eval p.src p.dst
    ((d : F) • c.lower p.src p.dst p.row) = _
  rw [map_smul,row,← mul_smul]

/-- Missing mathematical step for an arbitrary nonzero support: locate a
single edge and its complementary interval in the actual matrix. The
incoming low cofactor is required only in the previous linear span. -/
def Columns.located (w : W → F) : Prop :=
  ∃ (i k : W) (t : Chart F V), a.graph i k ∧
    t.contacts (c.left i k) (c.right i k) ∧
    t.low.read ∈ Submodule.span F (Set.range (c.lower i k)) ∧
    t.displays (axis F a.live i) (axis F a.live k) w

theorem Columns.expansion [Fintype X] (w : W → F) (h : w ≠ 0 → c.located w) :
    ∃ (k : ℕ) (p : Fin k → Pick W X) (b : Fin k → F),
      (∀ i, a.graph (p i).src (p i).dst) ∧ w = ∑ i, b i • a.dir (p i) := by
  by_cases z : w = 0
  · exact ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp [z]⟩
  obtain ⟨i,k,t,edge,old,lower,rep⟩ := h z
  obtain ⟨u,eq⟩ := t.projective old rep
  let b := (↑u * t.core.det : F)
  change w = b • c.eval i k t.low.read at eq
  obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp lower
  let e := (Fintype.equivFin X).symm
  refine ⟨_,fun j => ⟨i,k,e j⟩,fun j => b * f (e j),fun _ => edge,?_⟩
  rw [eq,← hf,map_sum,Finset.smul_sum]
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,c.row,← mul_smul]

/-- Supply the matrix and inventory conditions, leaving the graph
construction and the case analysis on supports explicit. -/
theorem Columns.sound [Fintype X]
    (build : ∃ q, Build a.coeff a.live a.edges a.picks q)
    (symm : ∀ i k, a.graph i k → a.graph k i)
    (sub : ∀ i k, tree a.edges i k → a.graph i k)
    (connected : ∀ b, Beta.Keeps (tree a.edges) a.coeff b → Beta.Keeps a.graph a.coeff b)
    (marked : ∀ i, ¬Beta.Live a.coeff i → Beta.Flag a.graph a.coeff i →
      Beta.Flag (tree a.edges) a.coeff i)
    (pick : ∀ p ∈ a.picks, c.selected x U j p)
    (locate : ∀ R : Selection n, R ⊆ U → R.card = j → x R ≠ 0 → c.located (x R)) :
    a.Sound x U j := by
  obtain ⟨q,h⟩ := build
  exact ⟨⟨q,h⟩,symm,sub,connected,marked,
    fun p hp => c.real (pick p hp) (TreeBasis.nonzero h.independent p hp),
    fun R inc len => c.expansion (x R) (locate R inc len)⟩

end UMP.HI.Face.Stair.Layout.Forest
