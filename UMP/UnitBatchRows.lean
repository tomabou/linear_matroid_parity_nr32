import UMP.SweepUpdate

/-!
# Full dictionary rows through a two-column pivot

The physical rows never move. A pivot overwrites two singleton rows with
the coordinates for the newly accepted pair and corrects every other row,
including all the previously accepted pair rows, by the same two factors.
-/
namespace UMP.UnitBatch
open Augment Dictionary UnitPhase Finset Module
variable {F : Type} [Field F] {r n : ℕ} {A M : PairMatrix F r n}
  {s : Selection n} {Z : Finset (Fin r)} {i : Fin n} {x y z : Fin r}

abbrev Tag (n : ℕ) := Option (Fin n × Bool)

def Knows (A : PairMatrix F r n) (s : Selection n) (Z : Finset (Fin r))
    (M : PairMatrix F r n) (z : Fin r) (tag : Tag n) : Prop :=
  ∃ L : (Fin r → F) →ₗ[F] F,
    (∀ j, M z j = L (fun t => A t j)) ∧
    (∀ k ∈ s, ∀ d, L (fun t => A t (k,d)) = if tag = some (k,d) then 1 else 0) ∧
    (∀ j ∈ Z, L (Pi.single j 1) = if z = j then 1 else 0)

theorem Knows.start (A : PairMatrix F r n) (z : Fin r) :
    Knows A ∅ univ A z none := by
  refine ⟨LinearMap.proj z, fun j => rfl, by simp, ?_⟩
  intro j _
  simp [Pi.single_apply]

theorem Knows.single (h : Completed A s Z) (z : ↥Z)
    (k : Knows A s Z M z.val none) (j : Fin n × Bool) :
    M z.val j = fundamental h (.inr z) j := by
  obtain ⟨L,reads,real,one⟩ := k
  have eq : L = h.basis.coord (.inr z) := by
    apply h.basis.ext
    rintro (⟨⟨a,ha⟩,b⟩|⟨w,hw⟩)
    · rw [Basis.coord_apply, Basis.repr_self_apply, h.basis_apply]
      exact (real a ha b).trans (by simp)
    · rw [Basis.coord_apply, Basis.repr_self_apply, h.basis_apply]
      exact (one w hw).trans (by simp [Subtype.ext_iff, eq_comm])
  rw [reads,eq]
  rfl

theorem Knows.pair (h : Completed A s Z) (hi : i ∈ s) {d : Bool}
    (k : Knows A s Z M z (some (i,d))) (off : z ∉ Z) (j : Fin n × Bool) :
    M z j = fundamental h (.inl (⟨i,hi⟩,d)) j := by
  obtain ⟨L,reads,real,one⟩ := k
  have eq : L = h.basis.coord (.inl (⟨i,hi⟩,d)) := by
    apply h.basis.ext
    rintro (⟨⟨a,ha⟩,b⟩|⟨w,hw⟩)
    · rw [Basis.coord_apply, Basis.repr_self_apply, h.basis_apply]
      exact (real a ha b).trans (by simp [Subtype.ext_iff, eq_comm])
    · rw [Basis.coord_apply, Basis.repr_self_apply, h.basis_apply]
      have e : z ≠ w := by rintro rfl; contradiction
      exact (one w hw).trans (by simp [e])
  rw [reads,eq]
  rfl

/-- Solve on two physical rows for the correction that makes the two
new columns into the two corresponding unit vectors. -/
def coeff (u v : Fin r → F) (x y z : Fin r) : F × F :=
  let D := u x * v y - u y * v x
  let a := (if z = x then 1 else 0) - u z
  let b := (if z = y then 1 else 0) - v z
  ((a * v y - b * u y) / D, (u x * b - v x * a) / D)

def mix (M : PairMatrix F r n) (i : Fin n) (x y : Fin r) : PairMatrix F r n :=
  Matrix.of fun z j =>
    let f := coeff (fun w => M w (i,false)) (fun w => M w (i,true)) x y z
    M z j + f.1 * M x j + f.2 * M y j

theorem mix_new (h : delta M i x y ≠ 0) (z : Fin r) (b : Bool) :
    mix M i x y z (i,b) = if z = (if b then y else x) then 1 else 0 := by
  unfold delta at h
  cases b <;> simp only [mix,coeff,Matrix.of_apply,Bool.false_eq_true,ite_false,ite_true]
    <;> rw [div_mul_eq_mul_div,div_mul_eq_mul_div,add_assoc,← add_div,← eq_sub_iff_add_eq',div_eq_iff h] <;> ring

def renew (i : Fin n) (x y z : Fin r) (a : Tag n) : Tag n :=
  if z = x then some (i,false) else if z = y then some (i,true) else a

theorem Knows.change {a : Tag n} (k : Knows A s Z M z a)
    (kx : Knows A s Z M x none) (ky : Knows A s Z M y none)
    (det : delta M i x y ≠ 0)
    (old : ∀ b, a ≠ some (i,b))
    (occ : z = x ∨ z = y → a = none) :
    Knows A (insert i s) ((Z.erase x).erase y) (mix M i x y) z (renew i x y z a) := by
  obtain ⟨L,rl,el,ul⟩ := k
  obtain ⟨X,rx,ex,ux⟩ := kx
  obtain ⟨Y,ry,ey,uy⟩ := ky
  let f := coeff (fun w => M w (i,false)) (fun w => M w (i,true)) x y z
  let N := L + f.1 • X + f.2 • Y
  have reads (j) : mix M i x y z j = N (fun t => A t j) := by
    change M z j + f.1 * M x j + f.2 * M y j =
      L (fun t => A t j) + f.1 * X (fun t => A t j) + f.2 * Y (fun t => A t j)
    rw [rl,rx,ry]
  have ne : x ≠ y := by
    rintro rfl
    exact det (by simp [delta])
  refine ⟨N,reads,?_,?_⟩
  · intro j hj b
    by_cases hij : j = i
    · subst j
      rw [← reads, mix_new det]
      by_cases ez : z = x
      · subst z
        cases b <;> simp [renew,ne]
      by_cases ey' : z = y
      · subst z
        cases b <;> simp [renew,ez]
      cases b <;> simp [renew,ez,ey',old]
    have hm := (mem_insert.mp hj).resolve_left hij
    have e : renew i x y z a = some (j,b) ↔ a = some (j,b) := by
      unfold renew
      split
      · next eq => simp [occ (.inl eq), Ne.symm hij]
      · split
        · next eq => simp [occ (.inr eq), Ne.symm hij]
        · rfl
    simp [N,el j hm,ex j hm,ey j hm,e]
  · intro j hj
    obtain ⟨jy,m⟩ := mem_erase.mp hj
    obtain ⟨jx,m⟩ := mem_erase.mp m
    simp [N,ul j m,ux j m,uy j m,Ne.symm jx,Ne.symm jy]

end UMP.UnitBatch
