import UMP.WallBandsLogged
import UMP.WallPortSound

/-! # Exact multiplicity of the physical support

Deduplicate ordered pairs of active port addresses, not physical
positions. Each such pair pays for its full rectangle of physical
copies. The diagnostic identity includes inherited and private links.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {k : ℕ}

local instance portEqBandsMass : DecidableEq (Records.Port n r N F) := portEq

section
variable (s Z t j H prev ps)

def copiesAt (p : Records.Port n r N F) :=
  ∑ u : PointAt s Z t j H prev,
    if u ≠ Probe.test _ ∧ cell s Z t j H prev 0 u = p then 1 else 0

def activeKeys :=
  let f := Stream.frame s Z t j H prev
  let val := arcValue (lookupTip s Z t j H) (Matrix.of (tightTable s Z t j ps)) f
  ((arcs f).filter (fun z => decide (val z ≠ 0)) |>.map (Stream.Bands.endpoints f)).toFinset

theorem activeKeys_le :
    let f := Stream.frame s Z t j H prev
    (activeKeys s Z t j H prev ps).card ≤
      2*(f.pairs.length + f.spokes.length + f.links.length) := by
  intro f
  rw [← arcs_length]
  exact (List.toFinset_card_le _).trans
    ((List.length_map _).le.trans (List.length_filter_le _ _))

end

omit [DecidableEq F] [Field F] in
private theorem term {I R : Type} [DecidableEq I] [DecidableEq R]
    (w u v : I) (key : I → R) (keys : Finset (R × R)) :
    (if u ≠ w ∧ v ≠ w ∧ (key u,key v) ∈ keys then 1 else 0) =
    ∑ z ∈ keys, (if u ≠ w ∧ key u = z.1 then 1 else 0) *
      (if v ≠ w ∧ key v = z.2 then 1 else 0) := by
  by_cases a : u = w
  · simp [a]
  by_cases b : v = w
  · simp [b]
  simp only [a,b,ne_eq,not_false_eq_true,true_and]
  symm
  trans ∑ z ∈ keys, if z = (key u,key v) then 1 else 0
  · apply sum_congr rfl
    rintro ⟨x,y⟩ _
    by_cases s : key u = x
    · by_cases t : key v = y
      · simp [s,t]
      · simp [s,t,Ne.symm t]
    · simp [s, Ne.symm s]
  · rw [sum_ite_eq']

omit [DecidableEq F] [Field F] in
private theorem matrix_term {I R : Type} [DecidableEq I] [DecidableEq R] [Fintype I]
    (w : I) (key : I → R) (keys : Finset (R × R))
    (P : I → I → Prop) [dec : ∀ u v, Decidable (P u v)]
    (spec : ∀ u v, P u v ↔ u ≠ w ∧ v ≠ w ∧ (key u,key v) ∈ keys) :
    (∑ u, ∑ v, if P u v then 1 else 0) =
      ∑ z ∈ keys, (∑ u, if u ≠ w ∧ key u = z.1 then 1 else 0) *
        (∑ v, if v ≠ w ∧ key v = z.2 then 1 else 0) := by
  simp only [sum_mul]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro v _
  refine Eq.trans ?_ (term w u v key keys)
  exact ite_congr (propext (spec u v)) (fun _ => rfl) (fun _ => rfl)

variable {A : PairMatrix F r n} {x y : Node n r N}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
include h good bound hit cut valid

theorem ordinary_mem (u v : PointAt s Z t j H prev) :
    let log := ds.map Step2.pivot
    ordinaryTable s Z t j H log (table s Z t j H prev) u v ≠ 0 ↔
      u ≠ Probe.test _ ∧ v ≠ Probe.test _ ∧
        (cell s Z t j H prev 0 u,cell s Z t j H prev 0 v) ∈ activeKeys s Z t j H prev log := by
  intro log
  simp only [activeKeys,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · intro nz
    have nu : u ≠ Probe.test _ := fun eq => nz (eq ▸ ordinary_row _ _ _ _ _ _ _ _)
    have nv : v ≠ Probe.test _ := fun eq => nz (eq ▸ ordinary_col _ _ _ _ _ _ _ _)
    rw [ordinaryTable_eq _ _ _ _ _ _ _ 0] at nz
    obtain ⟨z,m,addr,value,_⟩ := expandedTest_bucket h good bound hit cut valid
      (fun _ w => w) nu nv nz 0
    exact ⟨nu,nv,z,⟨m,value.trans_ne nz⟩,addr⟩
  · rintro ⟨nu,nv,z,⟨mem,nz⟩,addr⟩
    rw [ordinaryTable_eq _ _ _ _ _ _ _ 0]
    exact (arc_sound (k := 0) h good bound hit cut valid nu nv mem addr nz).trans_ne nz

theorem mass_eq :
    physicalMass s Z t j H prev (ds.map Step2.pivot) =
      ∑ z ∈ activeKeys s Z t j H prev (ds.map Step2.pivot),
        copiesAt s Z t j H prev z.1 * copiesAt s Z t j H prev z.2 := by
  exact matrix_term (Probe.test _) (cell s Z t j H prev 0)
    (activeKeys s Z t j H prev (ds.map Step2.pivot))
    (fun u v => ordinaryTable s Z t j H (ds.map Step2.pivot) (table s Z t j H prev) u v ≠ 0)
    (dec := fun u v => inferInstance) (fun u v => ordinary_mem h good bound hit cut valid u v)

end UMP.HI.PhaseLink.Reduced.Static.Join
