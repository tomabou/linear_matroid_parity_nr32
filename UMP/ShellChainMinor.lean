import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Static shell chains as a determinant identity

The matrix on buds, exits and external vertices is arbitrary. Construct the
selected minor with one entrance per selected option. A successful selection
is a prefix in each shell, with no stage used twice, and the determinant is
exactly that on the buds, last exits and external vertices.
-/
namespace UMP.Shell.Chain
open Matrix Sum

variable {F I R : Type*} [Field F] [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R]

/-- Entrance rows are private unit rows. The exit block need not vanish. -/
theorem det_pair (C : Matrix I I F) :
    (fromBlocks (0 : Matrix I I F) 1 (-1) C).det = 1 := by
  have h := Matrix.det_mul (fromBlocks (0 : Matrix I I F) 1 (-1) C)
    (fromBlocks (1 : Matrix I I F) 0 1 1)
  rw [det_fromBlocks_zero₁₂, det_one, one_mul, mul_one, fromBlocks_multiply] at h
  rw [← h]
  simp [det_fromBlocks_one₁₁]

/-- Simultaneous forced-edge expansion. The exit rows/columns have arbitrary
contacts with retained vertices. Both skew signs are built in. -/
theorem det_forced (C : Matrix I I F) (B : Matrix (I ⊕ I) R F)
    (E : Matrix R (I ⊕ I) F) (D : Matrix R R F)
    (hb : ∀ i j, B (inl i) j = 0) (he : ∀ j i, E j (inl i) = 0) :
    (fromBlocks (fromBlocks (0 : Matrix I I F) 1 (-1) C) B E D).det = D.det := by
  let W : Matrix R (I ⊕ I) F := Matrix.of fun j t => Sum.elim (fun i => E j (inr i)) (fun _ => 0) t
  have hw : W * fromBlocks (0 : Matrix I I F) 1 (-1) C = E := by
    ext j i
    cases i <;> simp [mul_apply, Fintype.sum_sum_type, W, he, one_apply]
  have hz : W * B = 0 := by
    ext j i
    simp [mul_apply, Fintype.sum_sum_type, W, hb]
  have h := Matrix.det_mul (fromBlocks 1 0 W 1)
    (fromBlocks (fromBlocks (0 : Matrix I I F) 1 (-1) C) B 0 D)
  simpa [det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,fromBlocks_multiply,
    hw,hz,det_pair] using h

variable {K P J : Type*} (k : P → K) (t : P → ℕ)

/-- Steps start at zero. A selected option at step zero uses the original bud. -/
abbrev V (P J : Type*) := P ⊕ (P ⊕ J)

abbrev prev (q p : P) : Prop := k q = k p ∧ t q + 1 = t p

def Prefix : Prop :=
  Function.Injective (fun p => (k p, t p)) ∧ ∀ p, t p ≠ 0 → ∃ q, prev k t q p

theorem Prefix.earlier (hp : Prefix k t) (p : P) (m : ℕ) (hm : m < t p) :
    ∃ q, k q = k p ∧ t q = m := by
  suffices ∀ n (a : P), t a = n → m < n → ∃ q, k q = k a ∧ t q = m from
    this (t p) p rfl hm
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro a ha hn
    obtain ⟨b,hk,ht⟩ := hp.2 a (by omega)
    by_cases h : m = n
    · exact ⟨b,hk,by omega⟩
    obtain ⟨q,hq,hqt⟩ := ih b (by omega) (by omega)
    exact ⟨q,hq.trans hk,hqt⟩

/-- Forget the stage of each entrance. Only retained positions are used
to extract a minor of the given table. -/
def project : V P J → K ⊕ (P ⊕ J) := Sum.map k id

variable [DecidableEq K]

def later : V P J → Bool
  | inl p => decide (t p ≠ 0)
  | inr _ => false

def forced : V P J → V P J → Bool
  | inl p, inr (inl q) => decide (prev k t q p)
  | _, _ => false

/-- A later entrance meets exactly the exits on the preceding step in
its shell. All other contacts come from the static table. -/
def expanded (A : Matrix (K ⊕ P ⊕ J) (K ⊕ P ⊕ J) F) :
    Matrix (V P J) (V P J) F :=
  Matrix.of fun u v =>
    if later t u then (if forced k t u v then 1 else 0)
    else if later t v then (if forced k t v u then -1 else 0)
    else A (project k u) (project k v)

variable [DecidableEq P] [Fintype P] [DecidableEq J] [Fintype J]
    (A : Matrix (K ⊕ P ⊕ J) (K ⊕ P ⊕ J) F)

/-- A repeated head or later step gives identical rows. A missing
predecessor gives a zero row. -/
theorem prefix_of_det (hn : (expanded k t A).det ≠ 0) : Prefix k t := by
  constructor
  · intro p q eq
    simp only [Prod.mk.injEq] at eq
    by_contra ne
    apply hn
    apply Matrix.det_zero_of_row_eq (i := inl p) (j := inl q) (by simpa using ne)
    funext i
    rcases i with r | (r | r) <;>
      simp [expanded,later,forced,prev,project,eq.1,eq.2]
  · intro p ht
    by_contra miss
    apply hn
    apply Matrix.det_eq_zero_of_row_eq_zero (inl p)
    intro i
    rcases i with r | (r | r)
    · simp [expanded,later,forced,ht]
    · have he : ¬ prev k t r p := fun h => miss ⟨r,h⟩
      simp [expanded,later,forced,ht,he]
    · simp [expanded,later,forced,ht]

def keep : V P J → Bool
  | inl p => decide (t p = 0)
  | inr (inl q) => decide (¬∃ p, prev k t q p)
  | inr (inr _) => true

abbrev Rest (J : Type*) := {v : V P J // keep k t v = true}
abbrev Link := {p : P // t p ≠ 0}

/-- The compressed root sees only the bud and last exit of each active
shell, all external vertices, and nothing from inactive shells. -/
def compressed : Matrix (Rest k t J) (Rest k t J) F :=
  A.submatrix (fun u => project k u.val) (fun v => project k v.val)

section
variable {k t} (hp : Prefix k t)

noncomputable def Prefix.mate (h : Prefix k t) (p : Link t) :=
  (h.2 p p.property).choose

omit [DecidableEq P] [Fintype P] [DecidableEq K] in
theorem Prefix.mate_prev (h : Prefix k t) (p : Link t) : prev k t (h.mate p) p :=
  (h.2 p p.property).choose_spec

omit [DecidableEq P] [Fintype P] [DecidableEq K] in
theorem Prefix.prev_iff (h : Prefix k t) (p : Link t) (q : P) :
    prev k t q p ↔ q = h.mate p := by
  obtain ⟨hk,ht⟩ := h.mate_prev p
  refine ⟨fun ⟨a,b⟩ => h.1 (Prod.ext (a.trans hk.symm) ?_),fun e => e.symm ▸ h.mate_prev p⟩
  change t q = t (h.mate p)
  omega

omit [DecidableEq P] [Fintype P] [DecidableEq K] in
theorem Prefix.mate_inj (h : Prefix k t) : Function.Injective h.mate := by
  intro p q e
  obtain ⟨hk,ht⟩ := h.mate_prev p
  obtain ⟨ak,at'⟩ := h.mate_prev q
  rw [e] at hk ht
  exact Subtype.ext (h.1 (Prod.ext (hk.symm.trans ak) (ht.symm.trans at')))

noncomputable def Prefix.attach (h : Prefix k t) (J : Type*) :
    ((Link t ⊕ Link t) ⊕ Rest k t J) → V P J
  | inl (inl p) => inl p.val
  | inl (inr p) => inr (inl (h.mate p))
  | inr v => v.val

omit [DecidableEq P] [DecidableEq J] [Fintype J] in
theorem Prefix.link_not_kept (h : Prefix k t) (p : Link t ⊕ Link t) :
    keep k t (h.attach J (inl p)) = false := by
  rcases p with p | p
  · simp [attach,keep,p.property]
  · have hpre : ∃ q, prev k t (h.mate p) q := ⟨p,h.mate_prev p⟩
    simp [attach,keep,hpre]

omit [DecidableEq P] [DecidableEq J] [Fintype J] in
theorem Prefix.attach_bij (h : Prefix k t) (J : Type*) :
    Function.Bijective (h.attach J) := by
  constructor
  · intro u v e
    rcases u with u | u <;> rcases v with v | v
    · rcases u with p | p <;> rcases v with q | q <;>
        simp [attach,h.mate_inj.eq_iff,Subtype.val_inj] at e ⊢ <;> exact e
    · have ht := h.link_not_kept (J := J) u
      rw [e] at ht
      have h' : keep k t v.val = false := ht
      simp [v.property] at h'
    · have ht := h.link_not_kept (J := J) v
      rw [← e] at ht
      have h' : keep k t u.val = false := ht
      simp [u.property] at h'
    · exact congrArg inr (Subtype.ext e)
  · intro v
    by_cases hkeep : keep k t v = true
    · exact ⟨inr ⟨v,hkeep⟩,rfl⟩
    rcases v with p | (q | j)
    · exact ⟨inl (inl ⟨p,by simpa [keep] using hkeep⟩),rfl⟩
    · have he : ∃ p, prev k t q p := by simpa [keep] using hkeep
      obtain ⟨p,hq⟩ := he
      let a : Link t := ⟨p,by have := hq.2; omega⟩
      exact ⟨inl (inr a),congrArg inr (congrArg inl ((h.prev_iff a q).mp hq).symm)⟩
    · exact (hkeep rfl).elim

omit [DecidableEq P] [DecidableEq J] [Fintype J] in
theorem keep_ordinary (v : Rest k t J) : later t v.val = false := by
  obtain ⟨v,h⟩ := v
  rcases v with p | q
  · have hp : t p = 0 := of_decide_eq_true h
    simp [later,hp]
  · rfl

omit [DecidableEq P] [DecidableEq J] [Fintype J] in
theorem keep_not_forced (p : P) (v : Rest k t J) :
    forced k t (inl p) v.val = false := by
  obtain ⟨v,h⟩ := v
  rcases v with q | (q | j)
  · rfl
  · have h' : ¬∃ r, prev k t q r := of_decide_eq_true h
    have nf : ¬prev k t q p := fun e => h' ⟨p,e⟩
    simp [forced,nf]
  · rfl
end

/-- Exact determinant identity under the prefix condition, in all
characteristics. No invertibility hypothesis on any table. -/
theorem det_expanded (hp : Prefix k t) :
    (expanded k t A).det = (compressed k t A).det := by
  let M := expanded k t A
  let e := Equiv.ofBijective (hp.attach J) (hp.attach_bij J)
  let u : Link t → V P J := fun p => inr (inl (hp.mate p))
  let b : Link t ⊕ Link t → V P J := fun j => hp.attach J (inl j)
  let w : Rest k t J → V P J := Subtype.val
  let C := M.submatrix u u
  let B := M.submatrix b w
  let E := M.submatrix w b
  have eq : M.submatrix e e = fromBlocks
      (fromBlocks (0 : Matrix (Link t) (Link t) F) 1 (-1) C) B E (compressed k t A) := by
    ext i j
    change M (hp.attach J i) (hp.attach J j) = _
    rcases i with (p | p) | p <;> rcases j with (q | q) | q
    · simp [M,expanded,Prefix.attach,later,p.property,forced]
    · simp [M,expanded,Prefix.attach,later,p.property,forced,hp.prev_iff,
        hp.mate_inj.eq_iff,one_apply,eq_comm (a := q) (b := p)]
    · rfl
    · simp [M,expanded,Prefix.attach,later,q.property,forced,hp.prev_iff,
        hp.mate_inj.eq_iff,one_apply,neg_ite]
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [M,expanded,Prefix.attach,keep_ordinary,compressed]
  rw [← det_submatrix_equiv_self e (expanded k t A),eq]
  apply det_forced
  · intro p q
    simp [B,M,b,w,Prefix.attach,expanded,later,p.property,keep_not_forced]
  · intro q p
    have hl : later t (inl p.val : V P J) = true := decide_eq_true p.property
    simp [E,M,b,w,Prefix.attach,expanded,keep_ordinary,hl,keep_not_forced]

/-- Singular in every invalid shape. For a valid shape the entire
nonsingularity test reduces to the terminal minor. -/
theorem nonsingular_iff :
    (expanded k t A).det ≠ 0 ↔ Prefix k t ∧ (compressed k t A).det ≠ 0 := by
  constructor
  · intro h
    have hp := prefix_of_det k t A h
    exact ⟨hp,(det_expanded k t A hp) ▸ h⟩
  · rintro ⟨hp,h⟩
    rwa [det_expanded k t A hp]


/-- The exterior row of a terminal exit cannot be zero. In particular
a dummy exit can occur only at a strictly interior step. -/
theorem terminal_contact (hn : (expanded k t A).det ≠ 0) (q : P)
    (last : ¬∃ p, prev k t q p) :
    ∃ v : Rest k t J, A (inr (inl q)) (project k v.val) ≠ 0 := by
  let u : Rest k t J := ⟨inr (inl q),decide_eq_true last⟩
  by_contra! miss
  apply ((nonsingular_iff k t A).mp hn).2
  exact det_eq_zero_of_row_eq_zero u miss

/-- External contacts of internal exits may change arbitrarily. -/
theorem change_interior (D : Matrix (K ⊕ P ⊕ J) (K ⊕ P ⊕ J) F)
    (agree : ∀ i j : Rest k t J,
      A (project k i.val) (project k j.val) = D (project k i.val) (project k j.val)) :
    (expanded k t A).det = (expanded k t D).det := by
  by_cases h : Prefix k t
  · have e : compressed k t A = compressed k t D := Matrix.ext agree
    rw [det_expanded k t A h,det_expanded k t D h,e]
  · have z (B : Matrix (K ⊕ P ⊕ J) (K ⊕ P ⊕ J) F) : (expanded k t B).det = 0 :=
      Classical.byContradiction fun hn => h (prefix_of_det k t B hn)
    rw [z,z]

end UMP.Shell.Chain
