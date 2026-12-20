import UMP.UnitHere

/-!
# Constant-size arithmetic at a physical endpoint

The helper denotes the root of the local transfer when addressing the
whole table. In a terminal graph its image is instead zero. Numerical
tests and the two kinds of private contacts are kept separate.
-/
namespace UMP.UnitWall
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

def basis (B : Catalog n r N F) (x : Node n r N) : Ray n r N F :=
  Tiny.one (Named.tag (B.base x) x)

def level (B : Catalog n r N F) (p : ID n r N) : Tag n r N → ℕ
  | .atom e b => (B.level (.inl (e,b))).toNat
  | .enter q k => 2*p.1 + 2 - ((B.info q).start+k)
  | .exit q k _ => (B.info q).start+k
  | .helper => (B.info p).start

def inside (B : Catalog n r N F) (p q : ID n r N) := B.atlas.owns q (B.info p).tip

def image (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) : Tag n r N → Ray n r N F
  | .atom e b => basis B (.inl (e,b))
  | .enter q k => if k = 1 then
      if inside B p q then Tiny.zero else basis B (B.info q).bud
    else Tiny.zero
  | .exit q k i => match i with
    | none => Tiny.zero
    | some h => (choiceAt (D q k) h).2
  | .helper => Tiny.zero

def active (B : Catalog n r N F) (p : ID n r N) : Tag n r N → Bool
  | .atom .. => true
  | .enter q k => decide (k = 1) && !inside B p q
  | .exit _ _ i => i.isSome
  | .helper => false

def column (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) : Tag n r N → Ray n r N F
  | .helper => basis B (B.info p).tip
  | z => image B D p z

def inherited (B : Catalog n r N F) (p : ID n r N) : Tag n r N → Bool
  | .enter q k => decide (k = 1) && inside B p q
  | .helper => true
  | _ => false

def gated (B : Catalog n r N F) (p : ID n r N) : Tag n r N → Bool
  | .exit q .. => inside B p q
  | .enter q k => decide (k ≠ 1) && inside B p q
  | _ => false

def denotes (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) (a : Atlas (Node n r N))
    (D : Bank n r N F) : Tag n r N → Records.Port n r N F
  | .helper => Records.anchor s Z t j H
  | z => Visible.port s Z t j H prev (Tag.see a D z)

namespace Here
variable {z : Tag n r N}
variable (w : Here h t j ps B D p prev)
include w

theorem within (m : q ∈ B.atlas.ring) :
    inside B p q = decide (lookupTip s Z t j (B.atlas.set p) ∈ B.atlas.set q) := by
  rw [inside,w.tip]
  exact Bool.eq_iff_iff.mpr ((w.fits.sound.test m _).trans decide_eq_true_iff.symm)

theorem unit (x : Node n r N) : (basis B x).value = Records.axis s Z x := by
  rw [basis,Tiny.value_one,w.fits.base]; rfl

theorem grade (m : Tag.Good B.atlas D z) :
    level B p z = (denotes s Z t j (B.atlas.set p) prev B.atlas D z).grade := by
  cases z with
  | helper => exact w.start
  | atom e b => rw [level,w.fits.level]; rfl
  | enter q k =>
    change _ = (Records.entrance s Z t j _ (B.atlas.set q) k).grade
    rw [Records.entrance_grade,w.stamp,level,(w.fits.info q m).2.2.2.2.2.1]
  | exit q k i => rw [level,(w.fits.info q m.1).2.2.2.2.2.1]; rfl

theorem picture (m : Tag.Good B.atlas D z) :
    (image B D p z).value = Visible.value s Z t j (B.atlas.set p) prev (Tag.see B.atlas D z) := by
  cases z with
  | helper => rfl
  | atom e b => exact w.unit _
  | enter q k =>
    have ze : (Tiny.zero : Ray n r N F).value = 0 := rfl
    by_cases one : k = 1 <;> by_cases inC : lookupTip s Z t j (B.atlas.set p) ∈ B.atlas.set q <;>
      simp [image,one,w.within m,inC,w.unit,(w.fits.info q m).2.1,Visible.value,Tag.see,
        Visible.port,Records.entrance,ze]
  | exit q k i =>
    cases i with
    | none => rfl
    | some a => exact (w.rows q m.1 k).get (index_bound m.2)

theorem coeff (m : Tag.Good B.atlas D z) :
    (column B D p z).value = (denotes s Z t j (B.atlas.set p) prev B.atlas D z).value := by
  cases z with
  | helper => rw [column,w.tip]; exact w.unit _
  | _ => exact w.picture m

theorem live (m : Tag.Good B.atlas D z) :
    active B p z = Visible.live s Z t j (B.atlas.set p) (Tag.see B.atlas D z) := by
  cases z with
  | enter q k => simp [active,w.within m,Visible.live,Tag.see]
  | exit q k i => cases i <;> rfl
  | _ => rfl

theorem inherit_flag (m : Tag.Good B.atlas D z) :
    inherited B p z = decide ((denotes s Z t j (B.atlas.set p) prev B.atlas D z).wire =
      .anchor) := by
  cases z with
  | enter q k =>
    by_cases one : k = 1 <;> by_cases inC : lookupTip s Z t j (B.atlas.set p) ∈ B.atlas.set q <;>
      simp [inherited,one,w.within m,inC,denotes,Tag.see,Visible.port,Records.entrance]
  | _ => rfl

theorem gate (m : Tag.Good B.atlas D z) :
    gated B p z = Join.hiddenExit (lookupTip s Z t j (B.atlas.set p))
      (denotes s Z t j (B.atlas.set p) prev B.atlas D z) := by
  cases z with
  | enter q k =>
    by_cases one : k = 1 <;> by_cases inC : lookupTip s Z t j (B.atlas.set p) ∈ B.atlas.set q <;>
      simp [gated,one,w.within m,inC,Join.hiddenExit,denotes,Tag.see,Visible.port,Records.entrance]
  | exit q k i => exact w.within m.1
  | _ => rfl

end Here
end UMP.UnitWall
