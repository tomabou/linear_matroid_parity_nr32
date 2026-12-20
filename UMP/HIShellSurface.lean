import UMP.HIShellPort
import UMP.ShellChainMinorAppend

/-! # A single static alternating table for the tapes and all their extensions -/
namespace UMP.HI.Face.Stair
open Finset Matrix Shell.Chain Sum
variable {I E F : Type} {n r : ℕ} [Field F] [DecidableEq I] [Fintype I]

abbrev Choice (I E : Type) := I × ℕ × E
abbrev Coord (I E : Type) (r : ℕ) := I ⊕ Choice I E ⊕ Fin r
abbrev Table (I E F : Type) (r : ℕ) := Matrix (Coord I E r) (Coord I E r) F
abbrev Slots (h : I → ℕ) := Σ i, Fin (h i)
def level {h : I → ℕ} (j : Slots h) : ℕ := j.2.val
def owner {h : I → ℕ} (j : Slots h) : I := j.1

omit [DecidableEq I] [Fintype I] in
theorem initial (h : I → ℕ) : Prefix (owner (h := h)) level := by
  constructor
  · rintro ⟨i,j⟩ ⟨a,b⟩ e
    obtain ⟨rfl,e⟩ := (Prod.mk.inj e : i = a ∧ j.val = b.val)
    rw [Fin.ext e]
  · rintro ⟨i,j⟩ hj
    change j.val ≠ 0 at hj
    exact ⟨⟨i,⟨j.val-1,by omega⟩⟩,rfl,by change j.val - 1 + 1 = j.val; omega⟩

abbrev Ends (h : I → ℕ) (D : Finset (Fin r)) :=
  Rest (owner (h := h)) level (↥D)

theorem last_iff (h : I → ℕ) (D : Finset (Fin r)) (j : Slots h) :
    keep owner level (inr (inl j) : Shell.Chain.V (Slots h) (↥D)) = true ↔
    j.2.val + 1 = h j.1 := by
  simp only [keep,decide_eq_true_eq]
  constructor
  · intro no
    by_contra ne
    exact no ⟨⟨j.1,⟨j.2.val+1,by have := j.2.isLt;omega⟩⟩,rfl,rfl⟩
  · rintro e ⟨p,hp,eq⟩
    have le := p.2.isLt
    change j.1 = p.1 at hp
    change j.2.val+1 = p.2.val at eq
    have := congrArg h hp
    omega

def top {h : I → ℕ} (D : Finset (Fin r)) (i : I) (hi : 0 < h i) : Ends h D :=
  ⟨inr (inl ⟨i,⟨h i-1,by omega⟩⟩),(last_iff _ _ _).mpr (by dsimp; omega)⟩

variable (B : Table I E F r) (x : I → Selection n → E) (g : Fin n → I)
    (h : I → ℕ) (D : Finset (Fin r))

def site (P : Selection n) (u : Ends h D) : Coord I E r :=
  match u.val with
  | inl j => inl j.1
  | inr (inl j) => inr (inl (j.1,j.2.val,x j.1 (part g P j.1)))
  | inr (inr d) => inr (inr d.val)

def boundary (P : Selection n) : Matrix (Ends h D) (Ends h D) F :=
  B.submatrix (site x g h D P) (site x g h D P)

def token (w : Tape I n) (j : Slots h) : Choice I E :=
  (j.1,j.2.val,x j.1 (w j.1 (j.2.val+1)))

def full : Matrix (Shell.Chain.V (Choice I E) (Fin r)) (Shell.Chain.V (Choice I E) (Fin r)) F :=
  expanded Prod.fst (fun y => y.2.1) B

def points (w : Tape I n) := choose (token x h w) (Subtype.val : ↥D → Fin r)

theorem unpack {m : Menu I n} {P : Selection n} {w : Tape I n}
    (fit : Fits g m w P) (len : size g P = h) :
    ((full B).submatrix (points x h D w) (points x h D w)).det =
    (boundary B x g h D P).det := by
  rw [full,points,restrict_expanded]
  let C := restrict B (token x h w) (Subtype.val : ↥D → Fin r)
  change (expanded (owner (h := h)) level C).det = _
  rw [det_expanded _ _ _ (initial h)]
  suffices eq : (Sum.map id (Sum.map (token x h w) (Subtype.val : ↥D → Fin r))) ∘
      (fun u : Ends h D => project owner u.val) = site x g h D P by
    unfold compressed C Shell.Chain.restrict boundary
    rw [submatrix_submatrix,eq]
  funext u
  obtain ⟨a,ha⟩ := u
  rcases a with j | (j | d)
  · rfl
  · have hj := (last_iff h D j).mp ha
    have hj := hj.trans (congrFun len j.1).symm
    have e := fit.2.2 j.1 (by omega)
    change inr (inl (j.1,j.2.val,x j.1 (w j.1 (j.2.val+1)))) =
      (inr (inl (j.1,j.2.val,x j.1 (part g P j.1))) : Coord I E r)
    rw [hj,e]
  · rfl

end UMP.HI.Face.Stair
