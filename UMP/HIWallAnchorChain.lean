import UMP.ShellChainMinor

/-!
# One inherited starting slot for an expanded family of chains

The starting slot is an existing exterior name. A first entrance of the
inheriting child has just one unit edge to it. All other children use
their ordinary rows. This works pointwise for every probe, including a
singular one and a starting slot with arbitrary other contacts.
-/

namespace UMP.Shell.Chain.Anchor
open Matrix Sum Finset

variable {F U : Type*} [Field F] [Fintype U] [DecidableEq U]

abbrev Other (p q : U) := {x : U // x ≠ p ∧ x ≠ q}

def order (p q : U) : ((Unit ⊕ Unit) ⊕ Other p q) → U :=
  Sum.elim (Sum.elim (fun _ => p) (fun _ => q)) Subtype.val

omit [DecidableEq U] [Fintype U] in
theorem order_bij {p q : U} (ne : p ≠ q) : Function.Bijective (order p q) := by
  constructor
  · rintro ((i|i)|i) ((j|j)|j) eq
    · rfl
    · exact (ne eq).elim
    · exact (j.property.1 eq.symm).elim
    · exact (ne eq.symm).elim
    · rfl
    · exact (j.property.2 eq.symm).elim
    · exact (i.property.1 eq).elim
    · exact (i.property.2 eq).elim
    · exact congrArg inr (Subtype.ext eq)
  intro x
  by_cases l : x = p
  · exact ⟨inl (inl ()),l.symm⟩
  by_cases r : x = q
  · exact ⟨inl (inr ()),r.symm⟩
  exact ⟨inr ⟨x,l,r⟩,rfl⟩

theorem drop_two (M : Matrix U U F) {p q : U} (ne : p ≠ q)
    (row : ∀ x, M p x = if x = q then 1 else 0)
    (col : ∀ x, M x p = if x = q then -1 else 0) :
    M.det = (M.submatrix (Subtype.val : Other p q → U) Subtype.val).det := by
  let e := Equiv.ofBijective (order p q) (order_bij ne)
  let b := Sum.elim (fun _ : Unit => p) (fun _ : Unit => q)
  let w : Other p q → U := Subtype.val
  let C := Matrix.of fun _ _ : Unit => M q q
  let B := M.submatrix b w
  let E := M.submatrix w b
  have eq : M.submatrix e e =
      fromBlocks (fromBlocks (0 : Matrix Unit Unit F) 1 (-1) C) B E (M.submatrix w w) := by
    ext x y
    change M (order p q x) (order p q y) = _
    rcases x with (i|i)|i <;> rcases y with (j|j)|j
    · simpa [order,ne] using row p
    · simpa [order,one_apply] using row q
    · rfl
    · simpa [order,one_apply] using col q
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  rw [← det_submatrix_equiv_self e M,eq]
  apply det_forced
  · intro _ z
    exact (row z.val).trans (ite_eq_right z.property.2)
  · intro z _
    exact (col z.val).trans (ite_eq_right z.property.2)

variable {K P J : Type*} [DecidableEq K] [DecidableEq J] [Fintype J]
    [DecidableEq P] [Fintype P] (k : P → K) (t : P → ℕ)
    (A : Matrix (K ⊕ P ⊕ J) (K ⊕ P ⊕ J) F) (i : K) (τ : J)

/-- Only the inheriting child's entrance row and column are replaced.
The slot τ is already present. There is no new copy of it. -/
def install : Matrix (K ⊕ P ⊕ J) (K ⊕ P ⊕ J) F :=
  Matrix.of fun x y =>
    if x = inl i then (if y = inr (inr τ) then 1 else 0)
    else if y = inl i then (if x = inr (inr τ) then -1 else 0)
    else A x y

omit [Fintype J] [Fintype P] in
theorem inactive (none : ∀ p, k p ≠ i) :
    expanded k t (install A i τ) = expanded k t A := by
  have away (x : V P J) : project k x ≠ inl i := by
    rcases x with p|z <;> simp [project,none]
  ext x y
  simp only [expanded,install,of_apply,ite_eq_right (away _)]

abbrev slot : Rest k t J := ⟨inr (inr τ),rfl⟩

abbrev first {p : P} (z : t p = 0) : Rest k t J := ⟨inl p,decide_eq_true z⟩

omit [Fintype J] [DecidableEq J] [DecidableEq P] in
theorem slot_iff (x : Rest k t J) :
    project k x.val = inr (inr τ) ↔ x = slot k t τ := by
  rcases x with ⟨p|v,_⟩ <;> simp [project,slot,Subtype.ext_iff]

omit [Fintype J] [DecidableEq J] [DecidableEq P] in
theorem first_iff (hp : Prefix k t) {p : P} (m : k p = i) (z : t p = 0)
    (x : Rest k t J) : project k x.val = inl i ↔ x = first k t z := by
  constructor
  · rcases x with ⟨q|v,h⟩
    · intro eq
      have a : k q = i := Sum.inl.inj eq
      have b : t q = 0 := of_decide_eq_true h
      have same := hp.1 (show (k q,t q) = (k p,t p) by rw [a,b,z,m])
      exact Subtype.ext (congrArg inl same)
    · simp [project]
  · rintro rfl
    simp [project,m]

theorem det_active_first (hp : Prefix k t) {p : P} (m : k p = i) (z : t p = 0) :
    (expanded k t (install A i τ)).det =
      ((compressed k t A).submatrix
        (Subtype.val : Other (first k t z) (slot k t τ) → Rest k t J) Subtype.val).det := by
  let M := compressed k t (install A i τ)
  have ne : first k t (J := J) z ≠ slot k t τ := by simp [first,slot,Subtype.ext_iff]
  have left : project k (inl p : V P J) = inl i := by simp [project,m]
  have pair : M.det = (M.submatrix
      (Subtype.val : Other (first k t z) (slot k t τ) → Rest k t J) Subtype.val).det := by
    apply drop_two M ne
    · intro x
      simp only [M,compressed,submatrix_apply,install,of_apply,left,ite_true,slot_iff k t τ]
    · intro x
      simp only [M,compressed,submatrix_apply,install,of_apply,left,ite_true,first_iff k t i hp m z,
        slot_iff k t τ]
      by_cases eq : x = first k t z
      · simp [eq,ne]
      · simp [eq]
  rw [det_expanded k t _ hp,pair]
  congr 1
  ext x y
  simp only [M,compressed,submatrix_apply,install,of_apply,first_iff k t i hp m z,
    ite_eq_right x.property.1,ite_eq_right y.property.1]


/-- A shape-independent description of the surviving positions after
a nonempty prefix uses the inherited starting slot. -/
abbrev Remain := {x : Rest k t J //
  project k x.val ≠ inl i ∧ project k x.val ≠ inr (inr τ)}

def retained : Matrix (Remain k t i τ) (Remain k t i τ) F :=
  (compressed k t A).submatrix (Subtype.val : Remain k t i τ → Rest k t J) Subtype.val

theorem det_active (hp : Prefix k t) (used : ∃ p, k p = i) :
    (expanded k t (install A i τ)).det = (retained k t A i τ).det := by
  obtain ⟨p,m⟩ := used
  have head : ∃ q, k q = i ∧ t q = 0 := by
    by_cases z : t p = 0
    · exact ⟨p,m,z⟩
    obtain ⟨q,a,b⟩ := hp.earlier _ _ p 0 (Nat.pos_of_ne_zero z)
    exact ⟨q,a.trans m,b⟩
  obtain ⟨q,mq,z⟩ := head
  let e : Other (first k t z) (slot k t τ) ≃ Remain k t i τ :=
    Equiv.subtypeEquivRight (fun x => by
      simp only [ne_eq,first_iff k t i hp mq z,slot_iff k t τ])
  rw [det_active_first k t A i τ hp mq z,← det_submatrix_equiv_self e (retained k t A i τ)]
  rfl

/-- No successful test is lost to a shape check. The two possible
terminal matrices use the original physical coefficients verbatim. -/
theorem anchor_test :
    (expanded k t (install A i τ)).det ≠ 0 ↔
      Prefix k t ∧ (if ∃ p, k p = i then (retained k t A i τ).det
        else (compressed k t A).det) ≠ 0 := by
  by_cases used : ∃ p, k p = i
  · rw [ite_eq_left used]
    constructor
    · intro nz
      have hp := prefix_of_det _ _ _ nz
      exact ⟨hp,by rwa [← det_active k t A i τ hp used]⟩
    · rintro ⟨hp,nz⟩
      rwa [det_active k t A i τ hp used]
  · rw [ite_eq_right used,inactive k t A i τ (fun p eq => used ⟨p,eq⟩),nonsingular_iff]

omit [DecidableEq J] [Fintype J] [DecidableEq P] in
theorem exit_iff (p : P) :
    (∃ x : Remain k t i τ, x.val.val = inr (inl p)) ↔ ¬∃ q, prev k t p q := by
  constructor
  · rintro ⟨⟨⟨u,m⟩,_⟩,eq⟩
    change u = inr (inl p) at eq
    rw [eq] at m
    exact of_decide_eq_true m
  · intro last
    exact ⟨⟨⟨inr (inl p),decide_eq_true last⟩,by simp [project]⟩,rfl⟩

omit [DecidableEq J] [Fintype J] [DecidableEq P] in
/-- The inherited child has exactly one surviving exit. Its index is
the last selected stage even when intermediate external columns vanish. -/
theorem terminal_unique (hp : Prefix k t) (used : ∃ p, k p = i) :
    ∃! p, k p = i ∧ (∃ x : Remain k t i τ, x.val.val = inr (inl p)) := by
  let S := univ.filter fun p => k p = i
  obtain ⟨p,m⟩ := used
  have ne : S.Nonempty := ⟨p,mem_filter.mpr ⟨mem_univ p,m⟩⟩
  obtain ⟨q,hq,big⟩ := S.exists_max_image t ne
  have mq := (mem_filter.mp hq).2
  refine ⟨q,⟨mq,(exit_iff k t i τ q).mpr ?_⟩,?_⟩
  · rintro ⟨r,eq,step⟩
    have bound := big r (mem_filter.mpr ⟨mem_univ _,eq.symm.trans mq⟩)
    omega
  rintro r ⟨mr,ex⟩
  have bound := big r (mem_filter.mpr ⟨mem_univ _,mr⟩)
  rcases bound.eq_or_lt with eq|lt
  · exact hp.1 (Prod.ext (mr.trans mq.symm) eq)
  have last := (exit_iff k t i τ r).mp ex
  apply (last _).elim
  rcases Nat.eq_or_lt_of_le lt with eq|lt'
  · exact ⟨q,mr.trans mq.symm,eq⟩
  obtain ⟨v,a,b⟩ := hp.earlier _ _ q (t r+1) lt'
  exact ⟨v,mr.trans (a.trans mq).symm,b.symm⟩

end UMP.Shell.Chain.Anchor
