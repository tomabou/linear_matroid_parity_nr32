import UMP.ShellChainMinorAppend

/-!
# Complementary contacts and the length of a successful extension

The two ends of a unit option have ages summing to d+1. A forced edge
to the preceding exit has age sum d. Complementarity is inherited by
the entire residual matrix and forces d options for two sources.
-/
namespace UMP.Shell.Chain
open Matrix Sum Finset

variable {F U I R : Type*} [Field F] [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] {d : ℕ} {g : U → ℕ} {M : Matrix U U F}

def Complementary (d : ℕ) (g : U → ℕ) (M : Matrix U U F) : Prop :=
  ∀ u v, M u v ≠ 0 → g u + g v = d

theorem Complementary.balance (h : Complementary d g M) (i j : I → U)
    (hn : (M.submatrix i j).det ≠ 0) :
    (∑ a, g (i a)) + (∑ a, g (j a)) = Fintype.card I * d := by
  rw [Matrix.det_apply'] at hn
  obtain ⟨σ,_,ne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have e (a : I) : g (i (σ a)) + g (j a) = d := by
    apply h
    intro hz
    have z : (∏ b, M.submatrix i j (σ b) b) = 0 := prod_eq_zero (mem_univ a) hz
    exact ne (by rw [z,mul_zero])
  rw [← Equiv.sum_comp σ (fun a => g (i a)),← sum_add_distrib]
  simp [e]

theorem Complementary.after (h : Complementary d g M) (i : I → U)
    (hi : (M.submatrix i i).det ≠ 0) : Complementary d g (residual M i) := by
  intro u v ne
  have hdet := det_probe M i (fun _ : Unit => u) (fun _ => v) hi
  rw [det_unique (n := Unit)] at hdet
  have eq := h.balance _ _ (hdet.trans_ne (mul_ne_zero hi ne))
  have old := h.balance i i hi
  simp [Fintype.sum_sum_type,add_mul] at eq
  omega

theorem Complementary.length (h : Complementary d g M) (i j : I → U) (s : Bool → U)
    (pair : ∀ a, g (i a) + g (j a) = d+1) (zero : ∀ v, g (s v) = 0)
    (hn : (M.submatrix (Sum.elim i (Sum.elim j s))
      (Sum.elim i (Sum.elim j s))).det ≠ 0) :
    Fintype.card I = d := by
  have eq := h.balance _ _ hn
  have total : (∑ a, g (i a)) + (∑ a, g (j a)) = Fintype.card I * (d+1) := by
    rw [← sum_add_distrib]
    simp [pair]
  simp [Fintype.sum_sum_type,zero,total,add_mul,mul_add] at eq
  omega

variable {K P J Q L : Type*} (k : P → K) (t : P → ℕ)
    (start : K → ℕ) (outside : J → ℕ) (d : ℕ)

/-- Bud, exit and exterior ages, respectively. -/
def staticAge : K ⊕ P ⊕ J → ℕ
  | inl a => d - start a
  | inr (inl p) => start (k p) + t p + 1
  | inr (inr j) => outside j

def age : V P J → ℕ
  | inl p => d - (start (k p) + t p)
  | inr v => staticAge k t start outside d (inr v)

variable [DecidableEq K] {k t start outside d}

omit [DecidableEq K] in
theorem unit_length (bound : ∀ p, start (k p) + t p ≤ d)
    (p : P) :
    age k t start outside d (inl p) + age k t start outside d (inr (inl p)) = d+1 := by
  have := bound p
  simp [age,staticAge]
  omega

theorem age_forced (bound : ∀ p, start (k p) + t p ≤ d)
    (u v : V P J) (he : forced k t u v = true) :
    age k t start outside d u + age k t start outside d v = d := by
  rcases u with p | i <;> rcases v with q | (q | j) <;> try contradiction
  obtain ⟨hk,ht⟩ : prev k t q p := of_decide_eq_true he
  have := bound p
  simp [age,staticAge,hk]
  omega

omit [DecidableEq K] in
theorem age_keep (u : V P J) (h : ¬later t u = true) :
    age k t start outside d u = staticAge k t start outside d (project k u) := by
  rcases u with p | r
  · have e : t p = 0 := by simpa [later] using h
    simp [age,e,project,staticAge]
  · rfl

theorem expand_tight {A : Matrix (K ⊕ P ⊕ J) (K ⊕ P ⊕ J) F}
    (bound : ∀ p, start (k p) + t p ≤ d)
    (hA : Complementary d (staticAge k t start outside d) A) :
    Complementary d (age k t start outside d) (expanded k t A) := by
  intro u v h
  simp only [expanded,of_apply] at h
  split at h
  · split at h
    · exact age_forced bound u v (by assumption)
    · contradiction
  · split at h
    · split at h
      · rw [add_comm]
        exact age_forced bound v u (by assumption)
      · contradiction
    · rw [age_keep u (by assumption),age_keep v (by assumption)]
      exact hA _ _ h

def arrange (I R : Type*) : V (I ⊕ R) Bool ≃ V I (V R Bool) :=
  (Equiv.sumAssoc (I ⊕ R) (I ⊕ R) Bool).symm.trans
    (((Equiv.sumSumSumComm I R I R).sumCongr (Equiv.refl Bool)).trans
      ((Equiv.sumAssoc (I ⊕ I) (R ⊕ R) Bool).trans
      ((Equiv.sumAssoc I I ((R ⊕ R) ⊕ Bool)).trans
        ((Equiv.refl I).sumCongr ((Equiv.refl I).sumCongr (Equiv.sumAssoc R R Bool))))))

/-- Measure a successful append on the very same global Schur table.
Each new chain step and each direct pair contributes exactly one. -/
theorem append_length [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
    {A : Matrix (K ⊕ P ⊕ J) (K ⊕ P ⊕ J) F}
    (bound : ∀ p, start (k p) + t p ≤ d)
    (hA : Complementary d (staticAge k t start outside d) A)
    (q : Q → P) (l : L → J)
    (h : ((expanded k t A).submatrix (choose q l) (choose q l)).det ≠ 0)
    (b : I → P) (u v : R → J) (s : Bool → J)
    (direct : ∀ r, outside (u r) + outside (v r) = d+1)
    (single : ∀ j, outside (s j) = 0)
    (g : ((residual (expanded k t A) (choose q l)).submatrix
      (choose b (Sum.elim u (Sum.elim v s))) (choose b (Sum.elim u (Sum.elim v s)))).det ≠ 0) :
    Fintype.card I + Fintype.card R = d := by
  let f : I ⊕ R → V P J := Sum.elim (fun p => inl (b p)) (fun r => inr (inr (u r)))
  let a : I ⊕ R → V P J := Sum.elim (fun p => inr (inl (b p))) (fun r => inr (inr (v r)))
  let j : Bool → V P J := fun z => inr (inr (s z))
  have eq : Sum.elim f (Sum.elim a j) =
      choose b (Sum.elim u (Sum.elim v s)) ∘ (arrange I R) := by
    funext x
    rcases x with (x | x) | ((x | x) | x) <;> rfl
  rw [← Fintype.card_sum]
  apply ((expand_tight bound hA).after _ h).length f a j _ single
  · rw [eq,← submatrix_submatrix,det_submatrix_equiv_self]
    exact g
  · rintro (p | r)
    · exact unit_length bound (b p)
    · exact direct r


/-- Every age has exactly two occupied vertices in one successful
extension. In particular a complementary block adds two rows and two
columns, even when several stages of a shell are traversed at once. -/
theorem Complementary.two (h : Complementary d g M) (i j : I → U) (s : Bool → U)
    (pair : ∀ a, g (i a) + g (j a) = d+1) (zero : ∀ v, g (s v) = 0)
    (hn : (M.submatrix (Sum.elim i (Sum.elim j s))
      (Sum.elim i (Sum.elim j s))).det ≠ 0) (n : ℕ) (hn' : n ≤ d) :
    (∑ x, if g (Sum.elim i (Sum.elim j s) x) = n then 1 else 0) = 2 := by
  let f := Sum.elim i (Sum.elim j s)
  change (M.submatrix f f).det ≠ 0 at hn
  rw [Matrix.det_apply'] at hn
  obtain ⟨σ,_,ne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have e (a : V I Bool) : g (f (σ a)) + g (f a) = d := by
    apply h
    intro hz
    have z : (∏ b, M.submatrix f f (σ b) b) = 0 := prod_eq_zero (mem_univ a) hz
    exact ne (by rw [z,mul_zero])
  let count := fun r : ℕ => ∑ x, if g (f x) = r then 1 else 0
  have opp (r : ℕ) (hr : r ≤ d) : count r = count (d-r) := by
    unfold count
    rw [← Equiv.sum_comp σ (fun a => if g (f a) = r then 1 else 0)]
    apply sum_congr rfl
    intro x _
    have := e x
    simp [show g (f (σ x)) = r ↔ g (f x) = d-r by omega]
  have step (r : ℕ) (hr : r < d) : count (d-r) = count (r+1) := by
    have hp (a : I) : g (i a) = d-r ↔ g (j a) = r+1 := by have := pair a; omega
    have hq (a : I) : g (j a) = d-r ↔ g (i a) = r+1 := by have := pair a; omega
    simp only [count,f,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hp,hq,zero]
    simp only [show 0 ≠ d-r by omega,show 0 ≠ r+1 by omega, ite_false,sum_const_zero,add_zero]
    rw [add_comm]
    congr 1
  change count n = 2
  have base : count 0 = 2 := by
    have pos (a : I) : g (i a) ≠ 0 ∧ g (j a) ≠ 0 := by
      have := pair a
      have hi : g (f (σ (inl a))) + g (i a) = d := e (inl a)
      have hj : g (f (σ (inr (inl a)))) + g (j a) = d := e (inr (inl a))
      omega
    have pi (a : I) := (pos a).1
    have pj (a : I) := (pos a).2
    simp only [count,f,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero]
    simp [pi,pj]
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [← step n (by omega),← opp n (by omega)]
    exact ih (by omega)


/-- Actual two-column times two-row correction for a fixed age on
the row side. The queried columns and their ages are arbitrary. -/
theorem Complementary.correction {X Y : Type*} (h : Complementary d g M)
    (i j : I → U) (s : Bool → U)
    (pair : ∀ a, g (i a) + g (j a) = d+1) (zero : ∀ v, g (s v) = 0)
    (hn : (M.submatrix (Sum.elim i (Sum.elim j s))
      (Sum.elim i (Sum.elim j s))).det ≠ 0)
    (n : ℕ) (hd : n ≤ d) (x : X → U) (y : Y → U) (hx : ∀ a, g (x a) = n) :
    ∃ (L : Matrix X (Fin 2) F) (R : Matrix (Fin 2) Y F),
      (residual M (Sum.elim i (Sum.elim j s))).submatrix x y =
        M.submatrix x y - L * R := by
  let f := Sum.elim i (Sum.elim j s)
  let onAge := fun a => g (f a) = d-n
  have card : Fintype.card {a // onAge a} = 2 := by
    simpa [Fintype.card_subtype,onAge,f] using h.two i j s pair zero hn (d-n) (by omega)
  let e := (Fintype.equivFinOfCardEq card).symm
  let T := (M.submatrix f f)⁻¹ * M.submatrix f id
  refine ⟨M.submatrix x (fun a => f (e a).val),T.submatrix (fun a => (e a).val) y,?_⟩
  ext a b
  rw [submatrix_apply,residual,Matrix.mul_assoc,Matrix.sub_apply,Matrix.sub_apply,
    submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
  congr 1
  change (∑ z, M (x a) (f z) * T z (y b)) =
    ∑ z, M (x a) (f (e z).val) * T (e z).val (y b)
  rw [← Fintype.sum_subtype_add_sum_subtype onAge,
    Equiv.sum_comp e (fun z => M (x a) (f z.val) * T z.val (y b))]
  apply add_eq_left.mpr
  apply sum_eq_zero
  intro z _
  have nz : g (f z.val) ≠ d-n := z.property
  have hzero : M (x a) (f z.val) = 0 := by
    by_contra ne
    have ht := h _ _ ne
    rw [hx] at ht
    omega
  rw [hzero,zero_mul]

end UMP.Shell.Chain
