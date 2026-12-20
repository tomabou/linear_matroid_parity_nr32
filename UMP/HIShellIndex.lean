import UMP.HIShellSurfaceRun
import UMP.ShellChainMinorGrade

/-!
# Physical options for a static list of witnesses

A record is addressed by block, zero-based offset and local list index.
There is exactly one record at an empty intermediate menu. Its empty
support is a marker, with zero exterior vector. No bound on the number
of all possible supports is used in defining the table.
-/
namespace UMP.HI.Face.Stair.Layout
open Finset Matrix Shell.Chain Sum
variable {I E F : Type} {n r : ℕ} {L : I → ℕ} {m : Menu I n}
    {x : I → Selection n → E} {w : Tape I n} {Q : Selection n}

def entries (l : List (Selection n)) : List (Selection n) :=
  if l = [] then [∅] else l

theorem entries_length (l : List (Selection n)) :
    (entries l).length = max 1 l.length := by
  cases l <;> simp [entries]

theorem entries_mem (l : List (Selection n)) (R : Selection n) :
    R ∈ entries l ↔ R ∈ l ∨ (l = [] ∧ R = ∅) := by
  cases l <;> simp [entries]

abbrev Index (L : I → ℕ) (m : Menu I n) :=
  Σ i, Σ j : Fin (L i), Fin (entries (m i (j.val+1))).length

abbrev Cell (L : I → ℕ) (m : Menu I n) (r : ℕ) := Shell.Chain.V (Index L m) (Fin r)

def support (p : Index L m) := (entries (m p.1 (p.2.1.val+1))).get p.2.2

def offset (p : Index L m) := p.2.1.val

/-- A missing level does not require a value of the true vector on ∅. -/
def safe [Zero E] (x : I → Selection n → E) (i : I) (R : Selection n) :=
  if R = ∅ then (0 : E) else x i R

def record [Zero E] (x : I → Selection n → E) (p : Index L m) : Choice I E :=
  (p.1, offset p, safe x p.1 (support p))

def locate [Zero E] (x : I → Selection n → E) :
    Cell L m r → Shell.Chain.V (Choice I E) (Fin r) := choose (record x) id

/-- A stage always fits if the final height fits. -/
theorem grades {d : ℕ} {start : I → ℕ} (cap : ∀ i, start i + L i ≤ d)
    (p : Index L m) :
    1 ≤ start p.1 + offset p + 1 ∧ start p.1 + offset p + 1 ≤ d ∧
    1 ≤ d - (start p.1 + offset p) ∧ d - (start p.1 + offset p) ≤ d ∧
    (d - (start p.1 + offset p)) + (start p.1 + offset p + 1) = d+1 := by
  have := cap p.1
  have : offset p < L p.1 := p.2.1.isLt
  omega

variable [DecidableEq I] {g : Fin n → I}

/-- Static list well-formedness, independent of spanning and cost. -/
def Genuine (g : Fin n → I) (L : I → ℕ) (m : Menu I n) : Prop :=
  ∀ i j R, R ∈ m i j → 0 < j ∧ j ≤ L i ∧ R ⊆ block g i ∧ R.card = j

theorem read [Zero E] (x : I → Selection n → E) (ok : Genuine g L m) (p : Index L m) :
    (support p ∈ m p.1 (offset p + 1) ∧ support p ⊆ block g p.1 ∧
      (support p).card = offset p + 1 ∧ (record x p).2.2 = x p.1 (support p)) ∨
    (m p.1 (offset p + 1) = [] ∧ support p = ∅ ∧ (record x p).2.2 = 0) := by
  have mem : support p ∈ entries (m p.1 (offset p + 1)) := List.get_mem _ _
  rcases (entries_mem _ _).mp mem with hm|⟨empty,dead⟩
  · obtain ⟨pos,_,sub,len⟩ := ok _ _ _ hm
    have ne : support p ≠ ∅ := card_pos.mp (len.symm ▸ pos) |>.ne_empty
    exact Or.inl ⟨hm,sub,len,by simp [record,safe,ne]⟩
  · exact Or.inr ⟨empty,dead,by simp [record,safe,dead]⟩

/-- First occurrence fixes a deterministic index, even in a list with duplicates. -/
def pick (ok : Genuine g L m) (fit : Fits g m w Q) (i : I) (j : ℕ)
    (hj : j < size g Q i) : Index L m :=
  let cap := (ok _ _ _ (fit.1 i (by omega))).2.1
  let mem := (entries_mem _ _).mpr (fit.2.1 i (j+1) (by omega) hj)
  ⟨i,⟨j,hj.trans_le cap⟩,⟨_,List.idxOf_lt_length_iff.mpr mem⟩⟩

theorem pick_support (ok : Genuine g L m) (fit : Fits g m w Q) (i : I) (j : ℕ)
    (hj : j < size g Q i) :
    support (pick ok fit i j hj) = w i (j+1) := by
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
    ((entries_mem _ _).mpr (fit.2.1 i (j+1) (by omega) hj)))

def used (ok : Genuine g L m) (fit : Fits g m w Q) (D : Finset (Fin r)) :=
  choose (fun a : Slots (size g Q) => pick ok fit a.1 a.2.val a.2.isLt)
    (Subtype.val : ↥D → Fin r)

theorem used_eq [Zero E] (x : I → Selection n → E) (ok : Genuine g L m)
    (fit : Fits g m w Q) (D : Finset (Fin r)) :
    locate x ∘ used ok fit D = points (safe x) (size g Q) D w := by
  funext a
  rcases a with j|(j|z)
  · change inl (j.1,j.2.val,safe x j.1 (support (pick ok fit j.1 j.2.val j.2.isLt))) =
      (inl (j.1,j.2.val,safe x j.1 (w j.1 (j.2.val+1))) : Shell.Chain.V _ (Fin r))
    rw [pick_support]
  · change inr (inl (j.1,j.2.val,safe x j.1 (support (pick ok fit j.1 j.2.val j.2.isLt)))) =
      (inr (inl (j.1,j.2.val,safe x j.1 (w j.1 (j.2.val+1)))) : Shell.Chain.V _ (Fin r))
    rw [pick_support]
  · rfl

variable [Zero E] [Field F] (B : Table I E F r) (x : I → Selection n → E)

def table (L : I → ℕ) (m : Menu I n) : Matrix (Cell L m r) (Cell L m r) F :=
  (full B).submatrix (locate x) (locate x)

variable [Fintype I]

theorem site_safe (D : Finset (Fin r)) (Q : Selection n) :
    site (safe x) g (size g Q) D Q = site x g (size g Q) D Q := by
  funext u
  rcases u with ⟨a|(a|z),_⟩
  · rfl
  · have ne : part g Q a.1 ≠ ∅ :=
      (card_pos.mp (Nat.zero_le a.2.val |>.trans_lt a.2.isLt)).ne_empty
    simp [site,safe,ne]
  · rfl


theorem physical_det (ok : Genuine g L m) (fit : Fits g m w Q) (D : Finset (Fin r)) :
    ((table B x L m).submatrix (used ok fit D) (used ok fit D)).det =
      (boundary B x g (size g Q) D Q).det := by
  rw [table,submatrix_submatrix,used_eq,unpack B _ _ _ _ fit rfl,
    boundary,boundary,site_safe]

end UMP.HI.Face.Stair.Layout
