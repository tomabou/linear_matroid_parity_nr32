import UMP.WallRecordRoundtrip

/-! Decoding a successful expanded determinant. Exterior rows keyed by
exits are linear evaluations of the stored physical columns. No
assumption about the prefix or the reality of a last exit is needed. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Records
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open scoped symmDiff
variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {k : ℕ} {row : ℕ → Entry n r N F}
    {q : Node n r N × Node n r N}

open Shell.Chain
namespace Plan
variable {prev : Cache n r N F} {xs : List (Pair n r N F)}
    {J : Type} [Fintype J] [DecidableEq J]

abbrev Address (xs : List (Pair n r N F)) (J : Type) :=
  (Fin n ⊕ Wall n r N) ⊕ Fin xs.length ⊕ J

def owner (xs : List (Pair n r N F)) (i : Fin xs.length) := (xs.get i).owner
def step (xs : List (Pair n r N F)) (i : Fin xs.length) := (xs.get i).index - 1

/-- Read all physical names. Values in the non-exit rows are arbitrary
here, so this applies also after installing an inherited tip. -/
def supply (xs : List (Pair n r N F)) (other : Matrix (Address xs J) (Address xs J) F)
    (forms : Fin xs.length → Address xs J → (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
    Matrix (Address xs J) (Address xs J) F :=
  Matrix.of fun u v =>
    match u with
    | .inr (.inl i) => forms i v (xs.get i).exit.value
    | _ => other u v

theorem ends_of_det {B : Matrix (Address xs J) (Address xs J) F}
    (quiet : ∀ i : Fin xs.length, (xs.get i).exit.value = 0 →
      ∀ u, B (.inr (.inl i)) u = 0)
    (nz : (expanded (owner xs) (step xs) B).det ≠ 0) : Ends xs := by
  intro p m last zero
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  have tail : ¬∃ q, Shell.Chain.prev (owner xs) (step xs) i q := by
    rintro ⟨q,same,num⟩
    have le := last _ (xs.get_mem q) same.symm
    dsimp only [step] at num
    omega
  obtain ⟨v,live⟩ := terminal_contact (owner xs) (step xs) B nz i tail
  exact live (quiet i zero _)

theorem decode_det (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    {B : Matrix (Address xs J) (Address xs J) F}
    (quiet : ∀ i : Fin xs.length, (xs.get i).exit.value = 0 →
      ∀ u, B (.inr (.inl i)) u = 0)
    (nz : (expanded (owner xs) (step xs) B).det ≠ 0) :
    let R := decode s Z t j H (extract xs)
    R ⊆ localSupport univ H ∧ R.card = xs.length ∧ Canonical s Z t j H prev R :=
  extract_spec c mh valid onTable (prefix_of_det _ _ B nz) (ends_of_det quiet nz)

theorem decode_supplied (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (other : Matrix (Address xs J) (Address xs J) F)
    (forms : Fin xs.length → Address xs J → (Node n r N ⊕ Node n r N → F) →ₗ[F] F)
    (nz : (expanded (owner xs) (step xs) (supply xs other forms)).det ≠ 0) :
    let R := decode s Z t j H (extract xs)
    R ⊆ localSupport univ H ∧ R.card = xs.length ∧ Canonical s Z t j H prev R ∧
    (0 < xs.length → ∀ β, Screen s Z t j ps H prev R β ↔ Named.LocalTest s Z t j ps H R β) := by
  have quiet (i : Fin xs.length) (zero : (xs.get i).exit.value = 0) (u : Address xs J) :
      supply xs other forms (.inr (.inl i)) u = 0 := by
    change forms i u (xs.get i).exit.value = 0
    rw [zero,map_zero]
  obtain ⟨sub,num,can⟩ := decode_det c mh valid onTable quiet nz
  exact ⟨sub,num,can,fun pos => can.recover c mh valid sub (num.symm ▸ pos)⟩

end Plan
end UMP.HI.PhaseLink.Reduced.Static.Records
