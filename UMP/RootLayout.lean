import UMP.HIShellActivePanel

/-! # The two incidences of each live physical record

A band between panels carries just the physical record identifier. At
the last band only, distinguish the two ends by a Boolean. At distance
one the last band immediately follows the source band.
-/
namespace UMP.HI.Face.Stair.Layout
open Sum

variable {I : Type} {n r : ℕ} {L : I → ℕ} {m : Menu I n} {start tip : I → ℕ}
    {a : ℕ} {Z : Finset (Fin r)}

def depth (start : I → ℕ) (a : ℕ) (p : Index L m) : ℕ :=
  min (2*a+1-(start p.1+offset p)) (start p.1+offset p+1)

def port (start : I → ℕ) (a : ℕ) (p : Index L m) (high : Bool) : Cell L m r :=
  if 2*a+1-(start p.1+offset p) ≤ start p.1+offset p+1 then
    if high then inr (inl p) else inl p
  else if high then inl p else inr (inl p)

theorem port_iff {p q : Index L m} {b c : Bool} :
    port (r := r) start a p b = port start a q c ↔ p = q ∧ b = c := by
  have id' (p : Index L m) (b : Bool) :
      Sum.elim some (Sum.elim some (fun _ => none)) (port (r := r) start a p b) = some p := by
    cases b <;> simp [port] <;> split <;> rfl
  constructor
  · intro eq
    have h := id' p b
    rw [eq,id'] at h
    cases Option.some.inj h
    refine ⟨rfl,?_⟩
    cases b <;> cases c <;> first | rfl | (simp [port] at eq; split at eq <;> contradiction)
  · rintro ⟨rfl,rfl⟩
    rfl

theorem port_grade (cap : ∀ i, start i + L i ≤ 2*a+1)
    (p : Index L m) (b : Bool) :
    height start (2*a+1) (port (r := r) start a p b) =
      if b then 2*a+2-depth start a p else depth start a p := by
  have := grades cap p
  cases b <;> unfold port <;> split <;>
    simp [height,Shell.Chain.age,Shell.Chain.staticAge,depth] <;> omega

theorem port_parity (cap : ∀ i, start i + L i ≤ 2*a+1)
    {p : Index L m} (live : Live start tip (2*a+1) p) (b : Bool) :
    (height start (2*a+1) (port (r := r) start a p b) +
      bit tip (port (r := r) start a p b)) % 2 = 1 := by
  have := grades cap p
  unfold Live at live
  cases b <;> unfold port <;> split <;>
    simp [height,Shell.Chain.age,Shell.Chain.staticAge,bit] <;> omega

abbrev Tier (L : I → ℕ) (m : Menu I n) (start tip : I → ℕ) (a b : ℕ) :=
  {p : Index L m // Live start tip (2*a+1) p ∧ depth start a p = b}

instance (p : Index L m) : Decidable (Live start tip (2*a+1) p) := by
  unfold Live
  infer_instance

def Band (L : I → ℕ) (m : Menu I n) (start tip : I → ℕ)
    (a : ℕ) (Z : Finset (Fin r)) : ℕ → Type
  | 0 => ↥Z
  | j+1 => Tier L m start tip a (j+1) × {b : Bool // j = a ∨ b = false}

instance [Fintype I] (j : ℕ) : Fintype (Band L m start tip a Z j) := by
  cases j <;> simp only [Band] <;> infer_instance

instance [DecidableEq I] (j : ℕ) : DecidableEq (Band L m start tip a Z j) := by
  cases j <;> simp only [Band] <;> infer_instance

def low : (j : ℕ) → Band L m start tip a Z j → Cell L m r
  | 0, z => inr (inr z.val)
  | _+1, u => port start a u.1.val false

def high (j : ℕ) (u : Band L m start tip a Z (j+1)) : Cell L m r :=
  port start a u.1.val (!u.2.val)

theorem low_injective (j : ℕ) (hj : j ≤ a) :
    Function.Injective (@low I n r L m start tip a Z j) := by
  cases j with
  | zero =>
    intro p q eq
    exact Subtype.ext (inr.inj (inr.inj eq))
  | succ j =>
    intro p q eq
    refine Prod.ext (Subtype.ext (port_iff.mp eq).1) (Subtype.ext ?_)
    exact (p.2.property.resolve_left (by omega)).trans
      (q.2.property.resolve_left (by omega)).symm

theorem high_injective (j : ℕ) :
    Function.Injective (@high I n r L m start tip a Z j) := by
  intro p q eq
  obtain ⟨e,f⟩ := port_iff.mp eq
  exact Prod.ext (Subtype.ext e) (Subtype.ext (by simpa using f))

theorem low_grade (cap : ∀ i, start i + L i ≤ 2*a+1)
    (j : ℕ) (_hj : j ≤ a) (u : Band L m start tip a Z j) :
    height start (2*a+1) (low j u) = j := by
  cases j with
  | zero => rfl
  | succ j => exact (port_grade cap _ false).trans u.1.property.2

theorem high_grade (cap : ∀ i, start i + L i ≤ 2*a+1)
    (j : ℕ) (_hj : j ≤ a) (u : Band L m start tip a Z (j+1)) :
    height start (2*a+1) (high j u) = 2*a+1-j := by
  rw [high,port_grade cap,u.1.property.2]
  have := u.2.property
  split <;> simp_all; omega

theorem low_parity (cap : ∀ i, start i + L i ≤ 2*a+1)
    (j : ℕ) (hj : j ≤ a) (u : Band L m start tip a Z j) :
    (j + bit tip (low j u))%2 = 1 := by
  cases j with
  | zero => rfl
  | succ j =>
    have h := port_parity (r := r) cap u.1.property.1 false
    rw [port_grade cap,u.1.property.2] at h
    exact h

theorem high_parity (cap : ∀ i, start i + L i ≤ 2*a+1)
    (j : ℕ) (hj : j ≤ a) (u : Band L m start tip a Z (j+1)) :
    (2*a+1-j + bit tip (high j u))%2 = 1 := by
  rw [← high_grade cap j hj u]
  exact port_parity cap u.1.property.1 _

def centerPair (Z : Finset (Fin r)) (p : Tier L m start tip a (a+1)) :
    Band L m start tip a Z (a+1) × Band L m start tip a Z (a+1) :=
  ((p,⟨false, Or.inl rfl⟩), (p,⟨true, Or.inl rfl⟩))

abbrev Batch (a : ℕ) := Unit ⊕ Fin a × Fin 2

theorem batch_card (a : ℕ) : Fintype.card (Batch a) = 2*a+1 := by
  simp [Batch,Nat.mul_comm,Nat.add_comm]

end UMP.HI.Face.Stair.Layout
