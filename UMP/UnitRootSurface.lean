import UMP.UnitRootNumbers

/-! # Reading a scalar entry from the signed, graded root matrix

Every vector is a list of at most two terms. Filter these terms locally
and read at most four entries from the table of the frozen chart.
-/
namespace UMP.UnitRoot
open UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}
open HI.Face.Stair HI.Face.Stair.Layout
variable {o : WallOutput s Z t j} {g b : ShellGroup s Z t j} {u : ↥(maxima s Z t j)}
open Stream.Bands
variable {z : Token n r N}
open Shell.Chain Matrix

section Mask
variable {W : Type} [DecidableEq W]

def clip (p : W → Bool) (x : Tiny W F) : Tiny W F :=
  ⟨x.terms.filter (fun z => p z.1), (List.length_filter_le _ _).trans x.small⟩

theorem clip_eq (p : W → Bool) (x : Tiny W F) (i : W) :
    (clip p x).value i = if p i then x.value i else 0 := by
  dsimp only [Tiny.value,clip]
  induction x.terms with
  | nil => simp [Tiny.expand]
  | cons a l ih =>
    obtain ⟨w,u⟩ := a
    by_cases e : i = w
    · subst w
      cases he : p i <;> simp [he,Tiny.expand,ih]
    cases h : p w <;> simp [h,Tiny.expand,e,ih]

theorem product_form [Fintype W] (M : Matrix W W F) (x y : Tiny W F) :
    Tiny.product M x y = Ports.form M x.value y.value := by
  rw [Tiny.product_eq]
  simp only [Ports.form,dotProduct,mulVec,Finset.mul_sum,mul_assoc]

end Mask

abbrev Address (n r N : ℕ) := Coord (Block n r N) ℕ r
abbrev Site (n r N : ℕ) := Shell.Chain.V (Token n r N) (Fin r)
abbrev Vertex (o : WallOutput s Z t j) := Cell (ceiling (menus o)) (staged (menus o)) r

def layer (B : Catalog n r N F) (x : Axis n r N) :=
  (B.level (Sum.elim id id x)).toNat

def raw (B : Catalog n r N F) (D : Bank n r N F) : Address n r N → Ray n r N F
  | .inl g => basis B (anchor B g)
  | .inr (.inl z) => (answer B D z).2
  | .inr (.inr i) => Tiny.one (.inl (unitRow n N i))

def screen (B : Catalog n r N F) (j : ℕ) (p : Address n r N) (x : Axis n r N) :=
  decide (layer B x = stage (origin B j) (2*j+1) p ∧ slotSide x = exterior (side B) p)

def signed (B : Catalog n r N F) (j : ℕ) : Matrix (Axis n r N) (Axis n r N) F :=
  Matrix.of fun x y => if layer B x + layer B y = 2*j+1 then
    Direct.skew (Matrix.of B.entry) x y else 0

def probe (B : Catalog n r N F) (D : Bank n r N F) (j : ℕ) (p : Address n r N) :=
  clip (screen B j p) (raw B D p)

def small (B : Catalog n r N F) (D : Bank n r N F) (j : ℕ) :
    Matrix (Address n r N) (Address n r N) F :=
  Matrix.of fun p q => Tiny.product (signed B j) (probe B D j p) (probe B D j q)

def matrix (B : Catalog n r N F) (D : Bank n r N F) (j : ℕ) :
    Matrix (Site n r N) (Site n r N) F :=
  expanded Prod.fst (fun z => z.2.1) (small B D j)

def truth (o : WallOutput s Z t j) (ps : List (Pivot (Node n r N))) :
    Matrix (Vertex o) (Vertex o) F :=
  Layout.table ((readPorts s Z t j).matrix (gradedForm s Z t j ps)) o.vector
    (ceiling (menus o)) (staged (menus o))

def contact (u : Vertex o) := project Prod.fst (locate o.vector u)

namespace Linked
variable (v : Linked h t j ps B D o)
include v

noncomputable def castSite : Vertex o → Site n r N :=
  Sum.map v.encode (Sum.map v.encode id)

noncomputable def address (u : Vertex o) : Address n r N := project Prod.fst (v.castSite u)

theorem layer_eq : layer B = slotLevel s Z t j := by
  unfold layer
  rw [v.fit.level]
  rfl

theorem signed_eq : signed B j = gradedForm s Z t j ps := by
  unfold signed
  rw [v.layer_eq,v.fit.tight]
  rfl

theorem raw_eq (u : Vertex o) :
    (raw B D (v.address u)).value =
      argument (readPorts s Z t j).bud (readPorts s Z t j).src (contact u) := by
  rcases u with p|p|i
  · change (basis B (anchor B (v.name p.1))).value = _
    rw [v.basis_eq,v.anchor_eq]
    rfl
  · exact (v.value_eq p).1
  · exact Tiny.value_one _

theorem screen_eq (u : Vertex o) (x : Axis n r N) :
    screen B j (v.address u) x = true ↔ (readPorts s Z t j).allowed (contact u) x := by
  rw [screen,decide_eq_true_iff,v.layer_eq,Ports.allowed]
  rcases u with p|p|i <;>
    simp only [address,castSite,Shell.Chain.project,Sum.map_inl,Sum.map_inr,id_eq,encode,stage,staticAge,exterior,
      v.origin_eq,v.side_eq] <;> rfl

theorem probe_eq (u : Vertex o) :
    (probe B D j (v.address u)).value = (readPorts s Z t j).vector (contact u) := by
  funext i
  simp only [probe,clip_eq,v.screen_eq,v.raw_eq,Ports.vector]

end Linked
end UMP.UnitRoot
