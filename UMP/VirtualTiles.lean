import UMP.RectTiles

/-!
# Materializing a rectangular update by actual tiles (§8.1)

The tile dimensions are computed by integer division and integer square
root. Each call is to Rect.run on one square output of side s. A short
outer side causes a split of the inner dimension. Otherwise the two outer
indices are split independently. Padding and cropping are explicit.
-/

namespace UMP.Virtual

open Finset Real

variable {a b c m n q k : ℕ}

def blocks (m s : ℕ) := (m + s - 1) / s

def rootUp (m : ℕ) := (m - 1).sqrt + 1

theorem blocks_le {s : ℕ} (hs : 0 < s) : blocks m s ≤ n ↔ m ≤ n * s := by
  unfold blocks
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hs, Nat.succ_mul]
  omega

theorem blocks_eq {s : ℕ} (hs : 0 < s) : blocks m s = ⌈(m : ℝ) / s⌉₊ := by
  have hh (u : ℕ) : blocks m s ≤ u ↔ ⌈(m : ℝ) / s⌉₊ ≤ u := by
    rw [blocks_le hs, Nat.ceil_le, div_le_iff₀ (show 0 < (s:ℝ) by positivity)]
    norm_cast
  exact le_antisymm ((hh _).mpr le_rfl) ((hh _).mp le_rfl)

theorem rootUp_eq (hm : 0 < m) : rootUp m = ⌈√(m : ℝ)⌉₊ := by
  have hh (u : ℕ) : rootUp m ≤ u ↔ ⌈√(m : ℝ)⌉₊ ≤ u := by
    rw [rootUp, Nat.succ_le_iff, Nat.sqrt_lt', Nat.ceil_le, Real.sqrt_le_iff,
      and_iff_right (Nat.cast_nonneg u)]
    norm_cast
    omega
  exact le_antisymm ((hh _).mpr le_rfl) ((hh _).mp le_rfl)

structure Plan (a c b : ℕ) where
  s : ℕ
  l : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  rows : a ≤ x*s
  cols : c ≤ y*s
  inner : b ≤ z*l
  narrow : l ≤ ⌈√(s:ℝ)⌉₊
  side : s = Rect.tileSide a c b
  count : x*y*z = Rect.tiles a c b

/-- Both cases use integer-only dimensions. -/
def plan (c : ℕ) (ha : 0 < a) (hb : 0 < b) : Plan a c b := by
  by_cases h : b^2 ≤ max a c
  · have h2 : 0 < b^2 := by positivity
    refine ⟨b^2, b, blocks a (b^2), blocks c (b^2), 1,
      (blocks_le h2).mp le_rfl, (blocks_le h2).mp le_rfl, by simp, ?_, ?_, ?_⟩
    · simp [Real.sqrt_sq (Nat.cast_nonneg b)]
    · exact (min_eq_right h).symm
    · simp [Rect.tiles, h, blocks_eq h2]
  · have hs : 0 < max a c := ha.trans_le (le_max_left _ _)
    have hl : 0 < rootUp (max a c) := Nat.succ_pos _
    refine ⟨max a c, rootUp (max a c), 1, 1, blocks b (rootUp (max a c)),
      by simp, by simp, (blocks_le hl).mp le_rfl, (rootUp_eq hs).le, ?_, ?_⟩
    · exact (min_eq_left (Nat.le_of_not_ge h)).symm
    · rw [blocks_eq hl]
      simp [Rect.tiles, h, rootUp_eq hs]

variable {F : Type} [CommRing F]

/-- Row and column padding need not use the same outer size. -/
theorem pad_rect {A B C : ℕ} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F) (i : Fin a) (j : Fin c) :
    (Rect.pad A B X * Rect.pad B C Y) (Fin.castLE ha i) (Fin.castLE hc j) = (X*Y) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective (Fin.castLE hb) (Fin.castLE_injective hb) _ _ ?_ ?_
  · intro t ht
    have hn : ¬t.val < b := by
      intro he
      exact ht ⟨⟨t.val,he⟩, rfl⟩
    simp [Rect.pad, hn]
  · intro t
    simp [Rect.pad]

structure Product (F : Type) (a c : ℕ) where
  value : Matrix (Fin a) (Fin c) F
  work : ℕ

namespace Plan

variable (p : Plan a c b) (R : Rect.Seed F q k) (hq : 2 ≤ q)

abbrev Index := (Fin p.x × Fin p.y) × Fin p.z

def index : p.Index ≃ Fin (p.x * p.y * p.z) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

def piece (X : Matrix (Fin (p.x*p.s)) (Fin (p.z*p.l)) F)
    (Y : Matrix (Fin (p.z*p.l)) (Fin (p.y*p.s)) F) (t : p.Index) : Rect.Result F p.s :=
  Rect.run R hq
    (Rect.table fun i u => X (finProdFinEquiv (t.1.1,i)) (finProdFinEquiv (t.2,u)))
    (Rect.table fun u j => Y (finProdFinEquiv (t.2,u)) (finProdFinEquiv (t.1.2,j)))

/-- Sum the stored tile entries across the inner blocks. -/
def assemble (parts : Vector (Rect.Result F p.s) (p.x*p.y*p.z)) :
    Matrix (Fin a) (Fin c) F :=
  Rect.table fun i j =>
    let r := finProdFinEquiv.symm (Fin.castLE p.rows i)
    let s := finProdFinEquiv.symm (Fin.castLE p.cols j)
    ∑ u : Fin p.z, (parts.get (p.index ((r.1,s.1),u))).value r.2 s.2

/-- The charge also reserves 128 units per padded output location for
building the two padded slices, summing partial results, adding to the
base table, and copying the cropped entries. -/
def product (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F) : Product F a c :=
  let XX := Rect.pad (p.x*p.s) (p.z*p.l) X
  let YY := Rect.pad (p.z*p.l) (p.y*p.s) Y
  let parts := Vector.ofFn fun t => p.piece R hq XX YY (p.index.symm t)
  ⟨p.assemble parts, ∑ t, ((parts.get t).work + 128*p.s^2)⟩

theorem piece_eq (X : Matrix (Fin (p.x*p.s)) (Fin (p.z*p.l)) F)
    (Y : Matrix (Fin (p.z*p.l)) (Fin (p.y*p.s)) F)
    (r : Fin p.x × Fin p.s) (s : Fin p.y × Fin p.s) :
    ∑ u : Fin p.z, (p.piece R hq X Y ((r.1,s.1),u)).value r.2 s.2 =
      (X*Y) (finProdFinEquiv r) (finProdFinEquiv s) := by
  simp only [piece, (Rect.run_spec R hq p.narrow _ _).1, Matrix.mul_apply, Rect.table_apply]
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp finProdFinEquiv
    (fun u => X (finProdFinEquiv r) u * Y u (finProdFinEquiv s))

theorem product_eq (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F) :
    (p.product R hq X Y).value = X * Y := by
  ext i j
  simp only [product, assemble, Rect.table_apply, Rect.vec_get, Equiv.symm_apply_apply]
  rw [piece_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact pad_rect p.rows p.inner p.cols X Y i j

/-- The charge for assembling an entire rectangular update with the fixed
coefficient tables. The padding overhead is included in the constant. -/
theorem product_cost {δ C : ℝ} {r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hr : b^2 ≤ r) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hp : ∀ m l : ℕ, 0 < m → l ≤ ⌈√(m:ℝ)⌉₊ →
      ∀ (X : Matrix (Fin m) (Fin l) F) (Y : Matrix (Fin l) (Fin m) F),
        ((Rect.run R hq X Y).work:ℝ) ≤ C * (m:ℝ)^(2+δ))
    (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F) :
    ((p.product R hq X Y).work:ℝ) ≤
      2 * (C+128) * (r:ℝ)^δ * Cost.shape a c ((b:ℝ)^2) := by
  let XX := Rect.pad (p.x*p.s) (p.z*p.l) X
  let YY := Rect.pad (p.z*p.l) (p.y*p.s) Y
  let pay := fun t => (p.piece R hq XX YY (p.index.symm t)).work + 128*p.s^2
  have hs : 0 < p.s := by rw [p.side]; unfold Rect.tileSide; positivity
  have hl : (p.s:ℝ)^2 ≤ (p.s:ℝ)^(2+δ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs) (by linarith)
  have ht (t : Fin (p.x*p.y*p.z)) : (pay t:ℝ) ≤ (C+128) * (p.s:ℝ)^(2+δ) := by
    have hwork : ((p.piece R hq XX YY (p.index.symm t)).work:ℝ) ≤ C * (p.s:ℝ)^(2+δ) :=
      hp p.s p.l hs p.narrow _ _
    unfold pay
    push_cast
    linarith only [hwork, hl]
  let e := finCongr p.count
  have hh := Rect.tiling_cost ha hb hr hδ (show 0 ≤ C+128 by positivity)
    (fun t => pay (e.symm t)) (fun t => by rw [← p.side]; exact ht _)
  calc
    _ = ∑ t, (pay t:ℝ) := by
      simp only [product, Nat.cast_sum, Rect.vec_get]
      rfl
    _ = ∑ t, (pay (e.symm t):ℝ) := (Equiv.sum_comp e.symm (fun t => (pay t:ℝ))).symm
    _ ≤ _ := hh

end Plan

/-- One seed and one exponent constant work simultaneously for all buffer
dimensions. The only arithmetic assumption is the uniform rectangle theorem. -/
theorem all_products {δ : ℝ} (hδ : 0 < δ) (rect : Rect.Uniform F δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k) (C : ℝ), 0 < C ∧
      ∀ a b c r : ℕ, ∀ (ha : 0 < a) (hb : 0 < b), b^2 ≤ r →
      ∀ (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F),
        let res := (plan c ha hb).product R hq X Y
        res.value = X * Y ∧ (res.work:ℝ) ≤ C * (r:ℝ)^δ * Cost.shape a c ((b:ℝ)^2) := by
  obtain ⟨q,k,hq,R,C,hC,hp⟩ := rect
  refine ⟨q,k,hq,R,2*(C+128), by positivity, ?_⟩
  intro a b c r ha hb hr X Y
  exact ⟨Plan.product_eq _ _ _ _ _, Plan.product_cost _ _ _ ha hb hr hδ.le hC.le
    (fun m l hm hl XX YY => (hp m l hm hl XX YY).2) X Y⟩

end UMP.Virtual
