import UMP.HIWallSweep
import UMP.HIWallRestore

/-! # One positive-wall computation and one priced tiled sweep per hit -/

namespace UMP.HI.Face.Stair.Logged
set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse Layers PhaseLink.Reduced
open Root.UnitStep.Stack Real
variable {F : Type} [Field F] [DecidableEq F] {n r a f u v : ℕ} {s : Selection n}
    {Z : Finset (Fin r)} {A : PairMatrix F r n} {T : Stored.Packed F s Z}
    {δ B : ℝ}

/-- Local computation only. The caller performs the logged HI search,
wall scheduling, root layout, tiled sweep and final dictionary exchange. -/
abbrev Rule (F : Type) (n r : ℕ) :=
  Selection n → Finset (Fin r) → ℕ → State (Name n r) F →
    List (Frozen.Pivot (Name n r)) → Static.Step n r (2*n+r) F

def OnWalls (A : PairMatrix F r n) (rule : Rule F n r) : Prop :=
  ∀ {s : Selection n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z} {a : ℕ}
    {t : State (Name n r) F} {ds : List (Step2 (Name n r))} {x y : Name n r},
    2 ≤ a → a < longLayer r →
    ∀ h : Completed A s Z, Stored.unpack T = fundamental h → Ready A a s →
      (scheduleLog T (2*n+r) (a+1)).1 = .hit (t,ds) a x y →
      Static.CorrectStep s Z t a (ds.map Step2.pivot) (rule s Z a t (ds.map Step2.pivot))

variable (seed : Rect.Seed F u v) (hu : 2 ≤ u) {rule : Rule F n r}

def assemble (rule : Rule F n r) : Builder F n r := fun s Z a t ps =>
  let out := Static.output s Z t a (rule s Z a t ps)
  out.1.tiled seed hu ps

theorem OnWalls.provides (w : OnWalls A rule) (ad : Admissible A) :
    Provides A (assemble seed hu rule) := by
  intro s Z T a t ds x y lo hi h good rd hit _ _
  exact (w lo hi h good rd hit).local_output.tiled_certified seed hu h good
    (Nat.le_add_right _ _) hit ad

structure Charge where
  layer : ℕ
  slots : ℕ
  reads : ℕ
  products : ℕ
  gains : ℕ
  repair : ℕ
  deriving Repr

noncomputable def allowance (n r : ℕ) (B δ : ℝ) := (16+9*B*(4*(r:ℝ))^δ)*(2*n)*r

private theorem rounds_bound {m d g : ℕ} (hr : 0 < r) (le : m ≤ 2*d*g) :
    (↑((m+r.sqrt)/(r.sqrt+1)) : ℝ) ≤ 1+2*d*g/√(r:ℝ) := by
  let k := (m+r.sqrt)/(r.sqrt+1)
  have h : k*(r.sqrt+1) ≤ r.sqrt+1+2*d*g :=
    (Nat.div_mul_le_self _ _).trans (by omega)
  have e : (k:ℝ)*((r.sqrt:ℝ)+1) ≤ (r.sqrt:ℝ)+1+2*d*g := by exact_mod_cast h
  have t : √(r:ℝ) ≤ (r.sqrt:ℝ)+1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast (Nat.lt_succ_sqrt' r).le⟩
  apply le_trans (b := 1+2*(d:ℝ)*g/((r.sqrt:ℝ)+1))
  · rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    change ((k:ℝ)-1)*_ ≤ _
    linarith
  · exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) t)

private theorem repair_bound (rate : Rate seed hu B δ) (pos : 0 < B)
    (ad : Admissible A) (h : Completed A s Z) (T : Stored.Packed F s Z)
    {p : Outcome n r} (ok : Closed h a p) :
    let z := Stored.tiledExchange seed hu p.last p.active T
    (↑(z.2.1+z.2.2) : ℝ) ≤ allowance n r B δ *
      (1+2*(↑(2*a+1:ℕ):ℝ)*p.gains/√(r:ℝ)) := by
  let rs := Panels.Exec.rows s p.last Z p.active
  have cap : rs.length ≤ 2*(2*a+1)*p.gains := by
    obtain ⟨e,_⟩ := ok.1.2
    have c := Fintype.card_congr e
    simp only [Fresh,Fintype.card_coe,Fintype.card_prod,Fintype.card_bool] at c
    unfold rs
    rw [Panels.Exec.rows_length,c]
    have dist := ok.2.1
    unfold distance at dist
    nlinarith
  have k := rounds_bound ad.1 cap
  let z := Stored.tiledExchange seed hu p.last p.active T
  obtain ⟨u,v⟩ := Stored.tiledExchange_charge seed hu rate pos ad h p.last p.active T
  have read : (z.2.1:ℝ) ≤ (↑((rs.length+r.sqrt)/(r.sqrt+1)):ℝ) * (16*(2*n)*r) := by
    exact_mod_cast u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (by unfold allowance; positivity))
  rw [Nat.cast_add]
  push_cast at v
  unfold allowance
  exact (add_le_add read v).trans (by dsimp [rs]; exact le_of_eq (by ring))

def Charge.within (n r : ℕ) (B δ : ℝ) (p : Charge) : Prop :=
  2*p.layer+1 ∈ Cost.short r ∧ p.slots ≤ n*p.layer ∧
  (p.reads : ℝ) ≤ 3625*(2*n)*r*√(1+(p.gains:ℝ)) ∧
  (p.products : ℝ) ≤ 540*B*(4*(r:ℝ))^δ*(2*n)*r*√(1+(p.gains:ℝ)) ∧
  (p.repair : ℝ) ≤ allowance n r B δ *
    (1+2*(↑(2*p.layer+1:ℕ):ℝ)*p.gains/√(r:ℝ))

/-- The observer is a specification of a run, without an efficiency
claim for evaluating the observation itself. -/
def observe (rule : Rule F n r) (T : Stored.Packed F s Z) (a : ℕ) :
    End F n r × Charge :=
  let z := scheduleLog T (2*n+r) (a+1)
  match z.1 with
  | .done (_,ds) => (⟨⟨s,Z,0,0⟩,T,z.2,ds.length⟩,⟨a,0,0,0,0,0⟩)
  | .hit (t,ds) j _ _ =>
    let ps := ds.map Step2.pivot
    let out := Static.output s Z t j (rule s Z j t ps)
    let p := (out.1.tiled seed hu ps).run
    let prices := out.1.charges seed hu ps
    let a := Stored.tiledExchange seed hu p.last p.active T
    (⟨p,a.1,z.2,ds.length⟩,
      ⟨j,out.2,prices.1,prices.2,p.gains,a.2.1+a.2.2⟩)

theorem observe_fst (rule : Rule F n r) (T : Stored.Packed F s Z) (a : ℕ) :
    (observe seed hu rule T a).1 = compressedPhase (assemble seed hu rule) T a := by
  simp only [observe,compressedPhase,Stored.tiledExchange_eq]
  cases (scheduleLog T (2*n+r) (a+1)).1 <;> rfl

theorem observe_spec (rate : Rate seed hu B δ) (pos : 0 < B)
    (w : OnWalls A rule) (ad : Admissible A)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (rd : Ready A a s) (lo : 2 ≤ a) (hi : a < longLayer r) :
    let z := observe seed hu rule T a
    z.2.layer = a ∧ z.2.gains = z.1.gains ∧ z.2.within n r B δ := by
  have lim := longLayer_short lo hi
  have bound := Nat.le_add_right (2*n) r
  simp only [observe]
  cases sig : (scheduleLog T (2*n+r) (a+1)).1 with
  | done z =>
    refine ⟨rfl,rfl,lim,Nat.zero_le _,?_,?_,?_⟩ <;> simp only [Nat.cast_zero,allowance] <;> positivity
  | hit z j x y =>
    obtain ⟨t,ds⟩ := z
    obtain ⟨eq,_,_,_⟩ := scheduleLog_open h good rd bound sig
    subst j
    have localOK := (w lo hi h good rd sig).local_output
    have cost := localOK.tiled_charge seed hu rate pos h good bound sig ad
    have done := (localOK.tiled_certified seed hu h good bound sig ad).close rd
    exact ⟨rfl,rfl,lim,Static.output_charge h good bound sig _,cost.1,cost.2,
      repair_bound seed hu rate pos ad h T done⟩

end UMP.HI.Face.Stair.Logged
