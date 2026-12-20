import UMP.WallRecoverTransfer
import Mathlib.Data.List.ProdSigma
import UMP.ShellBandProbeCheck

/-! # A finite recovery scan on the selected physical records

Inputs are a matrix without the test entries and the visible columns.
The computation does not receive a functional or a shape certificate.
The size bound below concerns the candidate list of one path only. -/

namespace UMP.Shell.Chain.Probe
open Matrix
variable {k : ℕ} {E F : Type} [Field F] [DecidableEq F] [AddCommGroup E] [Module F E]
    {h p f : ℕ}

abbrev Position (k : ℕ) := V (Fin k) Bool

def scan (M : Matrix (Position k) (Position k) F) (a : Position k → ℕ)
    (h p f : ℕ) (v : Position k → E) : List E :=
  if f ≤ h then
    let left := (front M a swap (indexed a) p (anchor _) (f-p)).map Prod.fst
    (left.filter fun u => decide (a u = f)).map v
  else
    let b := 2*h+1-f
    let left := (front M a swap (indexed a) p (anchor _) (b-p)).map Prod.fst
    let right := (rear M a swap (indexed a) h (h-b)).map Prod.fst
    ((left ×ˢ right).filter fun q => decide
      (a q.1 = b ∧ q.1 ≠ test _ ∧ a q.2.1 = f ∧ a q.2.2 = f)).map fun q =>
        direction M v q.1 q.2.1 q.2.2

variable {M : Matrix (Position k) (Position k) F} {a : Position k → ℕ}
    {v : Position k → E}

theorem scan_iff (tight : Complementary (2*h+1) a M)
    (pf : p ≤ f) (cap : f ≤ 2*h+1-p) (z : E) :
    z ∈ scan M a h p f v ↔ Recovered M a swap (anchor _) (test _) h p f v z := by
  unfold scan Recovered
  by_cases low : f ≤ h
  · simp only [low,↓reduceIte,List.mem_map,List.mem_filter,decide_eq_true_eq,
      front_spec (indexed_mem a),Nat.add_sub_of_le pf,and_assoc]
  have pb : p ≤ 2*h+1-f := by omega
  have bh : 2*h+1-f ≤ h := by omega
  have back {x y : Position k} (gx : a x = f) (gy : a y = f) :
      (x,y) ∈ (rear M a swap (indexed a) h (h-(2*h+1-f))).map Prod.fst ↔
      Tail M a swap h (2*h+1-f) x y :=
    rear_spec (indexed_mem a) tight _ _ (by omega) (by omega) (by omega)
  simp only [List.mem_map,Prod.exists] at back
  simp only [low,↓reduceIte,List.mem_map,List.mem_filter,List.mem_product,
    decide_eq_true_eq,front_spec (indexed_mem a),Nat.add_sub_of_le pb,Prod.exists]
  constructor
  · rintro ⟨u,x,y,⟨⟨path,last⟩,gu,nu,gx,gy⟩,eq⟩
    exact ⟨u,x,y,path,gu,nu,gx,gy,(back gx gy).mp last,eq⟩
  · rintro ⟨u,x,y,path,gu,nu,gx,gy,last,eq⟩
    exact ⟨u,x,y,⟨⟨path,(back gx gy).mpr last⟩,gu,nu,gx,gy⟩,eq⟩

theorem scan_iff_det (L : Layout a swap (anchor _) (test _) h p f)
    (num : f = p+k)
    (old : Complementary (2*h+1) a M)
    {B : Matrix (Position k) (Position k) F}
    (tight : Complementary (2*h+1) a B)
    (skew : ∀ i j, B i j = -B j i)
    (same : ∀ i, i ≠ test _ → ∀ j, j ≠ test _ → M i j = B i j)
    {β : E →ₗ[F] F} (row : ∀ i, a i = f → B (test _) i = -β (v i)) :
    (∃ z ∈ scan M a h p f v, β z ≠ 0) ↔ B.det ≠ 0 := by
  have pf : p ≤ f := by omega
  have size : Fintype.card (Position k) = 2*(f-p+1) := by
    simp only [Position,V,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    omega
  constructor
  · rintro ⟨z,mem,hit⟩
    exact ((scan_iff old pf L.cap z).mp mem).det L pf size old tight skew same row hit
  · intro nz
    obtain ⟨z,path,hit⟩ := recover_detect L tight skew same row (physical_shape L tight nz) nz
    exact ⟨z,(scan_iff old pf L.cap z).mpr path,hit⟩

/-- At most two low directions or eight signed directions, counting
both orders and possible zero directions in the second case. -/
theorem scan_length (sh : Shape a h p f) :
    (scan M a h p f v).length ≤ if f ≤ h then 2 else 8 := by
  by_cases low : f ≤ h
  · rw [scan,ite_eq_left low,ite_eq_left low]
    simp only [List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_map]
    exact (link_counts sh M _).1
  · rw [scan,ite_eq_right low,ite_eq_right low]
    simp only [List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_product,List.length_map,List.length_map]
    exact Nat.mul_le_mul (link_counts sh M _).1 (link_counts sh M _).2

/-- Bound on all emitted directions. A singular list can have paths
whose visible direction vanishes. They obey the same cardinality bound. -/
theorem scan_bound (L : Layout a swap (anchor _) (test _) h p f)
    (num : f = p+k) (tight : Complementary (2*h+1) a M) :
    (scan M a h p f v).length ≤ if f ≤ h then 2 else 8 := by
  by_cases empty : scan M a h p f v = []
  · simp [empty]
  obtain ⟨z,mem⟩ := List.exists_mem_of_ne_nil _ empty
  have pf : p ≤ f := by omega
  have size : Fintype.card (Position k) = 2*(f-p+1) := by
    simp only [Position,V,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    omega
  exact scan_length (((scan_iff tight pf L.cap z).mp mem).profile L pf size tight)

end UMP.Shell.Chain.Probe
