import UMP.UnitOneSpec

/-! # Converting the reference product budget to a scalar bound

The reference budget is needed solely for the tensor product calls.
Gathering, padding, plan construction, output assembly and entrywise
addition are costed by the actual run of the scalar queue. -/

namespace UMP.UnitOne
open Virtual Rect.Scalar
variable {F : Type} [Field F] {r n q k b : ℕ}
variable {R : Rect.Seed F q k} {hq : 2 ≤ q} {hr : 0 < r} {hb : 0 < b}

noncomputable def limit (r m b : ℕ) (U : ℝ) :=
  ⌊3*U + 3 + 5*(r:ℝ) + 128*Cost.shape r m ((b:ℝ)^2)⌋₊

theorem flush_bound {U : ℝ}
    (h : Buffer.Budget (plan (n*2) hr hb) R hq U) :
    FlushBound R hq hr hb n (limit r (n*2) b U) := by
  intro s hs
  apply Nat.le_floor
  let X := Rect.pad r b (Buffer.left s.pending)
  let Y := Rect.pad b (n*2) (Buffer.right s.pending)
  have full : (((plan (n*2) hr hb).product R hq X Y).work:ℝ) ≤ U :=
    h s.pending hs
  have ex := (Queue.flush_spec R hq hr hb s hs).2
  have hx := (Tile.product_spec R hq hr hb X Y).2
  have ez : ((Queue.flush R hq hr hb s).steps:ℝ) ≤
      ↑((Tile.product R hq hr hb X Y).steps + 128*(r*(n*2)+(r+n*2)*b^2) : ℕ) :=
    Nat.cast_le.mpr ex
  have hy := (Nat.cast_le (α := ℝ)).mpr hx
  unfold Cost.shape
  push_cast at ez hy ⊢
  linarith only [ez,hy,full]

theorem limit_le {m : ℕ} {U : ℝ} (hu : 0 ≤ U)
    (hr : 0 < r) (hm : r ≤ m) (hs : Cost.shape r m ((b:ℝ)^2) ≤ 9*r*(m:ℝ)) :
    (limit r m b U : ℝ) ≤ 3*U + 1160*(r:ℝ)*m := by
  have step := Nat.floor_le (show 0 ≤ 3*U+3+5*(r:ℝ)+128*Cost.shape r m ((b:ℝ)^2)
    by unfold Cost.shape; positivity)
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h2 : (r:ℝ) ≤ (r:ℝ)*m :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast hr.trans_le hm)
  exact step.trans (by linarith only [hs,h1,h2])

private theorem collect_bound {w p f m b r W : ℕ} {U L C δ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ)
    (hw : w ≤ 4096*r*m*b+f*W)
    (hp : p ≤ 4*b*r*m)
    (hb : (b:ℝ) ≤ 2*Real.sqrt r) (hf : (f:ℝ) ≤ 2*Real.sqrt r)
    (hW : (W:ℝ) ≤ 3*U+1160*(r:ℝ)*m)
    (hL : L ≤ 2*Real.sqrt r * U)
    (hU : U ≤ C*(4:ℝ)^δ * (r:ℝ)^δ * (9*r*(m:ℝ))) :
    (w:ℝ)+8*p+L+f*(r:ℝ)*m+r*(m:ℝ) ≤
      (11000+72*C*(4:ℝ)^δ)*(m:ℝ)*r*Real.sqrt r*(r:ℝ)^δ := by
  have hz := (Nat.cast_le (α := ℝ)).mpr hw
  have hq := (Nat.cast_le (α := ℝ)).mpr hp
  push_cast at hz hq
  have hs : (1:ℝ) ≤ Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
  have he : (1:ℝ) ≤ (r:ℝ)^δ := Real.one_le_rpow (by exact_mod_cast hr) hδ
  have fw := mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) W)
  have fr := mul_le_mul_of_nonneg_right hf (show 0 ≤ (r:ℝ)*m by positivity)
  have br := mul_le_mul_of_nonneg_right hb (show 0 ≤ (r:ℝ)*m by positivity)
  have w' := mul_le_mul_of_nonneg_left hW (Real.sqrt_nonneg (r:ℝ))
  have u' := mul_le_mul_of_nonneg_left hU (Real.sqrt_nonneg (r:ℝ))
  have s' := mul_le_mul_of_nonneg_right hs (show 0 ≤ (r:ℝ)*m by positivity)
  have e' := mul_le_mul_of_nonneg_right he (show 0 ≤ (r:ℝ)*m*Real.sqrt r by positivity)
  linarith only [hz,hq,fw,fr,br,w',u',hL,s',e',show 0 ≤ (r:ℝ)*m by positivity]

omit [Field F] in
theorem total_bound {m w b W : ℕ} {U C δ : ℝ} {t : UnitBatch.Output F r n}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hm : m = n*2)
    (hw : w ≤ 4096*r*m*b+t.flushes*W)
    (hp : t.probes ≤ 4*b*r*m)
    (hb : (b:ℝ) ≤ 2*Real.sqrt r) (hf : (t.flushes:ℝ) ≤ 2*Real.sqrt r)
    (hW : (W:ℝ) ≤ 3*U+1160*(r:ℝ)*m)
    (hL : (t.products:ℝ) ≤ 2*Real.sqrt r * U)
    (hU : U ≤ C*(4:ℝ)^δ * (r:ℝ)^δ * (9*r*(m:ℝ))) :
    ((w+t.work : ℕ):ℝ) ≤ (11000+72*C*(4:ℝ)^δ)*(m:ℝ)*r*Real.sqrt r*(r:ℝ)^δ := by
  have h := collect_bound hr hδ hw hp hb hf hW hL hU
  rw [UnitBatch.Output.work,← hm]
  push_cast
  linarith only [h]

end UMP.UnitOne
