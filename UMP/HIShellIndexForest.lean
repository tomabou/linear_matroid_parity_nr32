import UMP.HIShellIndexWidth
import UMP.ShellTreeBasisRecover

/-!
# From the actual signed forest picks to finite menus

The input to this construction is a forest traversal and its support
decoder at each height. Neither a basis of the true vectors nor a list
of all supports is needed. We separate the local cofactor obligations
(a signed expansion and the decoder law) from the forest traversal.
-/
namespace UMP.HI.Face.Stair.Layout
open Finset Shell.TreeBasis
variable {I W X F : Type} {n : ℕ} [DecidableEq W] [Field F]

/-- The code only needs the picked rows and their support decoder.
Graph and proof fields below describe their mathematical interpretation. -/
structure Forest (W X F : Type) (n : ℕ) [Field F] where
  graph : W → W → Prop
  coeff : W → X → F
  live : W → Bool
  edges : List (W × W)
  picks : List (Pick W X)
  decode : Pick W X → Selection n

namespace Forest
variable (a : Forest W X F n)

def records := a.picks.map a.decode
def dir := ray a.coeff (axis F a.live)

/-- The signed expansion is on edges of the original graph. The choices
of an expansion need not be unique or efficiently computable. -/
structure Sound (x : Selection n → W → F) (U : Selection n) (j : ℕ) : Prop where
  build : ∃ q, Build a.coeff a.live a.edges a.picks q
  symm : ∀ i k, a.graph i k → a.graph k i
  sub : ∀ i k, tree a.edges i k → a.graph i k
  connected : ∀ c, Shell.Beta.Keeps (tree a.edges) a.coeff c → Shell.Beta.Keeps a.graph a.coeff c
  marked : ∀ i, ¬Shell.Beta.Live a.coeff i → Shell.Beta.Flag a.graph a.coeff i →
    Shell.Beta.Flag (tree a.edges) a.coeff i
  real : ∀ p ∈ a.picks, a.decode p ⊆ U ∧ (a.decode p).card = j ∧
    ∃ c : Fˣ, x (a.decode p) = c • a.dir p
  expansion : ∀ R : Selection n, R ⊆ U → R.card = j →
    ∃ (k : ℕ) (p : Fin k → Pick W X) (c : Fin k → F),
      (∀ i, a.graph (p i).src (p i).dst) ∧
      x R = ∑ i, c i • a.dir (p i)

variable {a} {x : Selection n → W → F} {U : Selection n} {j : ℕ}

theorem Sound.genuine (h : a.Sound x U j) (R : Selection n) (mem : R ∈ a.records) :
    R ⊆ U ∧ R.card = j := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  exact ⟨(h.real p hp).1,(h.real p hp).2.1⟩

theorem Sound.independent (h : a.Sound x U j) :
    LinearIndependent F (fun i : Fin a.records.length => x (a.records.get i)) := by
  obtain ⟨q,b⟩ := h.build
  have len : a.records.length = (out a.coeff a.live a.picks).length := by
    simp [records,out]
  let e := finCongr len
  have transform (i : Fin a.records.length) :
      ∃ c : Fˣ, x (a.records.get i) = c • (out a.coeff a.live a.picks).get (e i) := by
    have hi : i.val < a.picks.length := by simpa [records] using i.isLt
    obtain ⟨c,hc⟩ := (h.real a.picks[i.val] (List.getElem_mem hi)).2.2
    refine ⟨c,?_⟩
    rw [List.get_eq_getElem,List.get_eq_getElem]
    simp only [records,out,List.getElem_map]
    exact hc
  choose c hc using transform
  rw [funext hc]
  exact (b.independent.comp e e.injective).units_smul c

theorem Sound.span (h : a.Sound x U j) (R : Selection n) (sub : R ⊆ U)
    (len : R.card = j) :
    x R ∈ Submodule.span F {z | ∃ S ∈ a.records, S ⊆ U ∧ S.card = j ∧ x S = z} := by
  let M := Submodule.span F {z | ∃ S ∈ a.records, S ⊆ U ∧ S.card = j ∧ x S = z}
  obtain ⟨q,b⟩ := h.build
  have le : space a.graph a.coeff (axis F a.live) ≤ M := by
    rw [← (b.basis h.symm h.sub h.connected h.marked).2.1]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have mem := List.get_mem (out a.coeff a.live a.picks) i
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
    rw [← eq]
    obtain ⟨inc,num,c,ev⟩ := h.real p hp
    have inside : x (a.decode p) ∈ M :=
      Submodule.subset_span ⟨a.decode p,List.mem_map_of_mem hp,inc,num,rfl⟩
    rw [ev] at inside
    exact (show a.dir p ∈ M by
      simpa using M.smul_mem (↑c⁻¹ : F) inside)
  obtain ⟨k,p,c,adj,dec⟩ := h.expansion R sub len
  rw [dec]
  apply le
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p i,adj i,rfl⟩)

end Forest

variable [DecidableEq I] {g : Fin n → I} {L : I → ℕ} {x : I → Selection n → W → F}
    (T : ∀ i, Fin (L i) → Forest W X F n)

/-- Only a finite number of levels are stored. Level zero and levels
beyond the terminal refer to the empty list. -/
def generate : Menu I n := fun i j =>
  if hj : 0 < j ∧ j ≤ L i then (T i ⟨j-1,by omega⟩).records else []

def Built (g : Fin n → I) (x : I → Selection n → W → F) : Prop :=
  ∀ i j, (T i j).Sound (x i) (block g i) (j.val + 1)

theorem generate_genuine (h : Built T g x) : Genuine g L (generate T) := by
  intro i j R mem
  unfold generate at mem
  split at mem
  · rename_i hj
    obtain ⟨inc,len⟩ := (h i _).genuine R mem
    dsimp only at len
    exact ⟨hj.1,hj.2,inc,by omega⟩
  · contradiction

theorem generate_independent (h : Built T g x) (i : I) (j : ℕ) (lt : j < L i) :
    LinearIndependent F (fun k : Fin (generate T i (j+1)).length =>
      x i ((generate T i (j+1)).get k)) := by
  have e : generate T i (j+1) = (T i ⟨j,lt⟩).records := by
    simp [generate,lt]
  suffices aux : ∀ l : List (Selection n), l = (T i ⟨j,lt⟩).records →
      LinearIndependent F (fun k : Fin l.length => x i (l.get k)) from aux _ e
  rintro _ rfl
  exact (h i ⟨j,lt⟩).independent

theorem generate_spans (h : Built T g x)
    (stop : ∀ i (R : Selection n), R ⊆ block g i → L i < R.card → x i R = 0) :
    Spans g (generate T) x F := by
  intro i R sub pos
  by_cases hi : R.card ≤ L i
  · let j : Fin (L i) := ⟨R.card-1,by omega⟩
    have len : R.card = j.val+1 := by dsimp [j]; omega
    have e : generate T i R.card = (T i j).records := by
      rw [generate,dite_eq_left (And.intro pos hi)]
    rw [e]
    have res := (h i j).span R sub len
    rwa [← len] at res
  · rw [stop i R sub (by omega)]
    exact Submodule.zero_mem _

end UMP.HI.Face.Stair.Layout

namespace UMP.HI.Face.Stair.Layout
open Finset Shell.TreeBasis Shell.ChainWidth
variable {I W X F : Type} {n r : ℕ} [DecidableEq W] [Field F]
    [DecidableEq I] {g : Fin n → I} {L tip : I → ℕ} {x : I → Selection n → W → F}
    {T : ∀ i, Fin (L i) → Forest W X F n}

/-- No coordinates outside the two active terminals of a recovered pick
can be charged to it, even if the actual support has many labels. -/
theorem Forest.Sound.sparse {a : Forest W X F n} {y : Selection n → W → F}
    {U : Selection n} {j : ℕ} (h : a.Sound y U j) (R : Selection n)
    (mem : R ∈ a.records) (z : W) (ne : y R z ≠ 0) :
    ∃ p ∈ a.picks, (z = p.src ∨ z = p.dst) ∧ a.live z = true := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  obtain ⟨c,ev⟩ := (h.real p hp).2.2
  have nz : a.dir p z ≠ 0 := by
    intro zero
    apply ne
    rw [ev,Pi.smul_apply,zero,smul_zero]
  refine ⟨p,hp,?_,?_⟩
  · by_contra! bad
    exact nz (Shell.TreeBasis.support p ⟨bad.1.symm,bad.2.symm⟩)
  · by_contra dead
    have vanish (u : W) : axis F a.live u z = 0 := by
      by_cases e : z = u
      · subst u
        simp [axis,dead]
      · simp [axis,apply_ite (fun f : W → F => f z),e]
    apply nz
    simp only [Forest.dir,ray,Pi.sub_apply,Pi.smul_apply,vanish,smul_zero,sub_zero]

structure Footprint (T : ∀ i, Fin (L i) → Forest W X F n)
    (U : Selection n) (tip : ℕ) (i : I) where
  buds : Buds U
  place : Raw U buds.n → ℕ
  coord : Raw U buds.n → W
  active : ∀ j : Fin (L i), j.val % 2 = tip → ∀ p ∈ (T i j).picks,
    ∀ z, (z = p.src ∨ z = p.dst) → (T i j).live z = true →
      ∃ a : ↥(layer place j.val), coord a.val = z

theorem generate_side (h : Built T g x) {i : I} {t : ℕ} {U : Selection n}
    (bits : t ≤ 1) (slots : Footprint T U t i)
    (terminal : ∃ R : Selection n, ∃ u : ℕ, R.card = L i ∧ u ≤ 1 ∧
      2*(R ∩ U).card + t = L i + u) :
    Nonempty (Side (x i) (generate T i) U (L i) t) := by
  obtain ⟨R,u,len,bu,count⟩ := terminal
  refine ⟨⟨R,len,u,bits,bu,count,slots.buds,slots.place,slots.coord,?_,?_⟩⟩
  · intro j hj
    exact generate_independent T h i j (mem_range.mp (mem_filter.mp hj).1)
  · intro j hj S mem z ne
    have lt := mem_range.mp (mem_filter.mp hj).1
    have mem' : S ∈ (T i ⟨j,lt⟩).records := by simpa [generate,lt] using mem
    obtain ⟨p,hp,pos,act⟩ := (h i _).sparse S mem' z ne
    exact slots.active ⟨j,lt⟩ (mem_filter.mp hj).2 p hp z pos act

/-- Use the same actual terminal to pay for both halves of the layout. -/
theorem terminal_pair (h : Built T g x) {s : Selection n} {i : I}
    (bits : tip i ≤ 1)
    (last : 0 < L i → ∃ R, R ∈ generate T i (L i))
    (count : ∀ (R : Selection n), R ⊆ block g i → 0 < R.card → x i R ≠ 0 →
      ∃ u : ℕ, u ≤ 1 ∧ 2*(R ∩ s).card + tip i = R.card + u) :
    ∃ R : Selection n, ∃ u : ℕ, R.card = L i ∧ u ≤ 1 ∧
      2*(R ∩ part g s i).card + tip i = L i + u ∧
      2*(R ∩ part g (univ \ s) i).card + (1 - tip i) = L i + (1-u) := by
  by_cases pos : 0 < L i
  · obtain ⟨R,hm⟩ := last pos
    obtain ⟨_,_,sub,len⟩ := generate_genuine T h i _ R hm
    have ne : x i R ≠ 0 := by
      obtain ⟨k,e⟩ := List.mem_iff_get.mp hm
      have lt : L i - 1 < L i := by omega
      have ind := generate_independent T h i _ lt
      rw [Nat.sub_add_cancel pos] at ind
      rw [← e]
      exact ind.ne_zero k
    obtain ⟨u,bu,term⟩ := count R sub (by omega) ne
    have left : R ∩ part g s i = R ∩ s := by
      rw [part,← inter_assoc,inter_right_comm,inter_eq_left.mpr sub]
    have right : R ∩ part g (univ \ s) i = R \ s := by
      rw [part,← inter_assoc,inter_right_comm,inter_eq_left.mpr sub]
      ext
      simp
    refine ⟨R,u,len,bu,?_⟩
    rw [left,right]
    have := card_sdiff_add_card_inter R s
    omega
  · refine ⟨∅,tip i,by simp; omega,bits,?_⟩
    simp [show L i = 0 by omega]

theorem generate_area [Fintype I] {A : PairMatrix F r n} {s : Selection n}
    (ind : Independent A s) (h : Built T g x) (bits : ∀ i, tip i ≤ 1)
    (last : ∀ i, 0 < L i → ∃ R, R ∈ generate T i (L i))
    (count : ∀ i (R : Selection n), R ⊆ block g i → 0 < R.card → x i R ≠ 0 →
      ∃ u : ℕ, u ≤ 1 ∧ 2*(R ∩ s).card + tip i = R.card + u)
    (rows : ∀ i, Footprint T (part g s i) (tip i) i)
    (cols : ∀ i, Footprint T (part g (univ \ s) i) (1-tip i) i) :
    let m := generate T
    (∑ i, L i) ≤ n ∧ Fintype.card (Row L m tip r) ≤ 6*r ∧
    Fintype.card (Col L m tip) ≤ 5*(2*n) ∧
    Fintype.card (Row L m tip r × Col L m tip) ≤ 30*(2*n)*r := by
  apply area (x := x) (g := g) ind
  · intro i
    apply Classical.choice
    apply generate_side h (bits i) (rows i)
    obtain ⟨R,u,len,bu,c,_⟩ := terminal_pair h (bits i) (last i) (count i)
    exact ⟨R,u,len,bu,c⟩
  · intro i
    apply Classical.choice
    apply generate_side h (Nat.sub_le _ _) (cols i)
    obtain ⟨R,u,len,_,_,c⟩ := terminal_pair h (bits i) (last i) (count i)
    exact ⟨R,1-u,len,Nat.sub_le _ _,c⟩

end UMP.HI.Face.Stair.Layout
