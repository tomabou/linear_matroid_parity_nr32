import UMP.WallBandsMass

/-! # Paying for compressed upper panels over all grades

One address is charged at most twice, once for each possible reachability
bit at its receiving endpoint. The grade is read from the first port
of the address. Distinct levels cannot spend the same charge twice.
This also applies to all copies of a private joint or inherited entrance.
-/

namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Stream.Bands
set_option synthInstance.maxSize 4096

private theorem folded_total {P F : Type} [Zero F] [DecidableEq F]
    (keys : Finset P) (level : P → ℕ) (l h : ℕ)
    {R C : ℕ → Type} [∀ f, Fintype (R f)] [∀ f, Fintype (C f)]
    (a : ∀ f, R f → C f → F) (addr : ∀ f, R f → C f → P)
    (flag : ∀ f, R f → Bool)
    (present : ∀ f, ∀ y : R f, ∀ x : C f, a f y x ≠ 0 →
      addr f y x ∈ keys ∧ level (addr f y x) = f)
    (unique : ∀ f, ∀ y z : R f, ∀ x w : C f, a f y x ≠ 0 → a f z w ≠ 0 →
      addr f y x = addr f z w → flag f y = flag f z → y = z ∧ x = w) :
    (∑ i ∈ range l, ∑ y, ∑ x, if a (h+1+i) y x ≠ 0 then 1 else 0) ≤ 2*keys.card := by
  let T := Σ i : Fin l, R (h+1+i.val) × C (h+1+i.val)
  let val (u : T) := a (h+1+u.1.val) u.2.1 u.2.2
  let key (u : T) := (addr (h+1+u.1.val) u.2.1 u.2.2,flag (h+1+u.1.val) u.2.1)
  have cost : (∑ i ∈ range l, ∑ y, ∑ x, if a (h+1+i) y x ≠ 0 then 1 else 0) =
      (univ.filter (fun u : T => val u ≠ 0)).card := by
    rw [card_filter,← Fin.sum_univ_eq_sum_range,Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type,val]
  rw [cost]
  have target : 2 * keys.card = (keys ×ˢ (univ : Finset Bool)).card := by
    simp [Nat.mul_comm]
  rw [target]
  refine card_le_card_of_injOn key ?_ ?_
  · intro u mu
    exact mem_product.mpr ⟨(present _ _ _ (mem_filter.mp mu).2).1,mem_univ _⟩
  · rintro ⟨i,y,x⟩ m ⟨j,z,w⟩ n e
    have ey : a (h+1+i.val) y x ≠ 0 := (mem_filter.mp m).2
    have ez : a (h+1+j.val) z w ≠ 0 := (mem_filter.mp n).2
    have eq : addr (h+1+i.val) y x = addr (h+1+j.val) z w := (Prod.mk.inj e).1
    have same : i = j := by
      have d := (present _ _ _ ey).2
      rw [eq,(present _ _ _ ez).2] at d
      exact Fin.ext (Nat.add_left_cancel d.symm)
    subst j
    obtain ⟨rfl,rfl⟩ := unique _ _ _ _ _ ey ez eq (Prod.mk.inj e).2
    rfl

variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {k : ℕ}
variable {A : PairMatrix F r n} {x y : Node n r N}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
include h good bound hit cut valid

theorem folded_present (d f : ℕ) (u v : PointAt s Z t j H prev) :
    let log := ds.map Step2.pivot
    let M := ordinaryTable s Z t j H log (table s Z t j H prev)
    let a := recoveryGrade s Z t j H d (table s Z t j H prev)
    let key := cell s Z t j H prev 0
    Probe.Sweep.panel M a (t.tick H) f u v ≠ 0 →
      (key (Probe.swap u),key v) ∈ activeKeys s Z t j H prev log ∧
        2*t.tick H+1 - (key (Probe.swap u)).grade = f := by
  intro log M a key nz
  unfold Probe.Sweep.panel at nz
  split at nz
  · next gd =>
    obtain ⟨off,_,mem⟩ := (ordinary_mem h good bound hit cut valid _ _).mp nz
    refine ⟨mem,?_⟩
    let xs := table s Z t j H prev
    let b := recoveryGrade s Z t j H 0 xs
    have L := recovery_layout h good bound hit cut valid
      (xs := xs) (fun _ m => m) (Nat.zero_le _)
    have nc : u ≠ Probe.anchor _ := by
      intro e
      have g : a (Probe.anchor _) = f+1 := e ▸ gd.1
      have q : a (Probe.anchor _) = 2*t.tick H+1-f := by
        rw [e] at gd
        exact gd.2
      have p : a (Probe.anchor _) ≤ t.tick H := L.ph
      omega
    have nt : u ≠ Probe.test _ := by
      intro e
      apply off; rw [e]; rfl
    have gu : b u = f+1 := (grade_off u nt).trans gd.1
    have eq : b (Probe.swap u) + b u = 2*t.tick H+1+1 := (L.pair u nc nt).2
    have g : (key (Probe.swap u)).grade = b (Probe.swap u) := portAt_grade _
    omega
  · exact (nz rfl).elim

/-- A pair of port keys and a single row bit suffice even for private
links. Row and column type families may vary with the grade. The
uniqueness requirement applies only to nonzero representative cells. -/
theorem folded_mass (d l : ℕ) {R C : ℕ → Type}
    [∀ f, Fintype (R f)] [∀ f, Fintype (C f)]
    (row : ∀ f, R f → PointAt s Z t j H prev)
    (col : ∀ f, C f → PointAt s Z t j H prev)
    (flag : ∀ f, R f → Bool) :
    let M := ordinaryTable s Z t j H (ds.map Step2.pivot) (table s Z t j H prev)
    let a := recoveryGrade s Z t j H d (table s Z t j H prev)
    let B := fun f y x => Probe.Sweep.panel M a (t.tick H) f (row f y) (col f x)
    let key := cell s Z t j H prev 0
    (∀ f, ∀ y z : R f, ∀ x w : C f, B f y x ≠ 0 → B f z w ≠ 0 →
      key (Probe.swap (row f y)) = key (Probe.swap (row f z)) →
      key (col f x) = key (col f w) → flag f y = flag f z → y = z ∧ x = w) →
    (∑ i ∈ range l, ∑ y, ∑ x, if B (t.tick H+1+i) y x ≠ 0 then 1 else 0) ≤
    4 * ((Stream.frame s Z t j H prev).pairs.length +
      (Stream.frame s Z t j H prev).spokes.length + (Stream.frame s Z t j H prev).links.length) := by
  intro M a B key unique
  let ps := ds.map Step2.pivot
  let keys := activeKeys s Z t j H prev ps
  have small := activeKeys_le s Z t j H prev ps
  refine le_trans (folded_total keys (fun z => 2*t.tick H+1-z.1.grade) l (t.tick H)
    B (fun f y x => (key (Probe.swap (row f y)),key (col f x))) flag
    (fun f y x => folded_present h good bound hit cut valid d f _ _) ?_) ?_
  · intro f y z x w nz nt eq hit
    exact unique f y z x w nz nt (Prod.mk.inj eq).1 (Prod.mk.inj eq).2 hit
  · dsimp only [keys]
    dsimp only at small
    omega

end UMP.HI.PhaseLink.Reduced.Static.Join
