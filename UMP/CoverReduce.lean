import UMP.CoverPerm
import UMP.ColorSatDefs

/-!
# One constraint per block of the completed dictionary

There is one projective variable per selected label, and a separate
projective variable per input label. Each singleton gives at most one
unit clause. A selected pair of rows gives either an equality through a
permutation of the projective line, a positive clause or no constraint.
-/

namespace UMP.Cover.Lines
open Augment Dictionary ColorSat Finset

abbrev Vars {n : ℕ} (s : Selection n) := ↥s ⊕ Fin n
abbrev Place {n r : ℕ} (s : Selection n) (Z : Finset (Fin r)) := (↥s ⊕ ↥Z) × Fin n
abbrev Link (V D : Type) := V × V × Equiv.Perm D
abbrev Cell (V D : Type) := Option (Clause V D) × Option (Link V D)

variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ} {s : Selection n}
    {Z : Finset (Fin r)}

def slabCell (B : Block F) (i : ↥s) (j : Fin n) : Cell (Vars s) (Dir F) :=
  if h : B.a * B.d = B.b * B.c then
    ((reduce B).map (fun c => ((.inl i,c.1),(.inr j,c.2))),none)
  else (none,some (.inl i,.inr j,perm B h))

def singletonCell (s : Selection n) (a b : F) (j : Fin n) : Cell (Vars s) (Dir F) :=
  ((force a b).map (fun d => ((.inr j,d),(.inr j,d))),none)

def cell (M : Data F s Z) : Place s Z → Cell (Vars s) (Dir F)
  | (.inl i,j) => slabCell (block M i j) i j
  | (.inr z,j) => singletonCell s (M (.inr z) (j,false)) (M (.inr z) (j,true)) j

def OK {V D : Type} (f : V → D) (c : Cell V D) :=
  (∀ u, c.1 = some u → Holds f u) ∧
    (∀ p, c.2 = some p → f p.1 = p.2.2 (f p.2.1))

variable (f : Vars s → Dir F)

theorem slabCell_ok (B : Block F) (i : ↥s) (j : Fin n) :
    OK f (slabCell B i j) ↔ Aligned (vec (f (.inl i))) (act B (vec (f (.inr j)))) := by
  by_cases h : B.a * B.d = B.b * B.c
  · rw [slabCell,dite_eq_left h,reduce_spec h]
    cases hh : reduce B with
    | none => simp [OK]
    | some p => obtain ⟨x,y⟩ := p; simp [OK,Holds]
  · rw [slabCell,dite_eq_right h,perm_iff B h]
    simp [OK]

theorem singletonCell_ok (a b : F) (j : Fin n) :
    OK f (singletonCell s a b j) ↔
      a * (vec (f (.inr j))).1 + b * (vec (f (.inr j))).2 = 0 := by
  rw [force_iff,singletonCell]
  cases force a b <;> simp [OK,Holds]

def leftDir (f : Vars s → Dir F) (i : ↥s) := vec (f (.inl i))
def rightDir (f : Vars s → Dir F) (j : Fin n) := vec (f (.inr j))

theorem cell_iff (M : Data F s Z) :
    (∀ x, OK f (cell M x)) ↔ Valid M (leftDir f) (rightDir f) := by
  constructor
  · intro h
    exact ⟨fun _ => vec_nz _,fun _ => vec_nz _,
      fun z j => (singletonCell_ok f _ _ _).mp (h (.inr z,j)),
      fun i j => (slabCell_ok f _ _ _).mp (h (.inl i,j))⟩
  · rintro ⟨_,_,hz,hi⟩ ⟨i|z,j⟩
    · exact (slabCell_ok f _ _ _).mpr (hi i j)
    · exact (singletonCell_ok f _ _ _).mpr (hz z j)

def places (s : Selection n) (Z : Finset (Fin r)) : List (Place s Z) :=
  order s Z ×ˢ List.finRange n

theorem full (x : Place s Z) : x ∈ places s Z := by
  rcases x with ⟨u,j⟩
  simp only [places,List.mem_product,order_full,List.mem_finRange,and_self]

def positives (M : Data F s Z) :=
  (places s Z).filterMap (fun x => (cell M x).1)

def links (M : Data F s Z) :=
  (places s Z).filterMap (fun x => (cell M x).2)

theorem decode_iff (M : Data F s Z) :
    (Sat (positives M) f ∧ ∀ p ∈ links M, f p.1 = p.2.2 (f p.2.1)) ↔
      Valid M (leftDir f) (rightDir f) := by
  rw [← cell_iff]
  constructor
  · rintro ⟨ha,hb⟩ x
    exact ⟨fun u hu => ha u (List.mem_filterMap.mpr ⟨x,full x,hu⟩),
      fun p hp => hb p (List.mem_filterMap.mpr ⟨x,full x,hp⟩)⟩
  · intro hx
    constructor
    · intro u hu
      obtain ⟨x,_,he⟩ := List.mem_filterMap.mp hu
      exact (hx x).1 u he
    · intro p hp
      obtain ⟨x,_,he⟩ := List.mem_filterMap.mp hp
      exact (hx x).2 p he

theorem normalize {M : Data F s Z} {v : ↥s → F × F} {w : Fin n → F × F}
    (h : Valid M v w) :
    ∃ f : Vars s → Dir F, Valid M (leftDir f) (rightDir f) := by
  obtain ⟨hv,hw,hz,hi⟩ := h
  refine ⟨Sum.elim (norm ∘ v) (norm ∘ w),fun _ => vec_nz _,fun _ => vec_nz _,?_,?_⟩
  · exact fun z j => (row_norm_iff _ _ (hw j)).mpr (hz z j)
  · exact fun i j => (act_norm_iff _ (hv i) (hw j)).mpr (hi i j)

theorem size (M : Data F s Z) (hr : 2*s.card+Z.card = r) :
    (positives M).length + (links M).length ≤ n*r := by
  have aux (l : List (Place s Z)) :
      (l.filterMap fun x => (cell M x).1).length +
        (l.filterMap fun x => (cell M x).2).length ≤ l.length := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      have h : (cell M x).1 = none ∨ (cell M x).2 = none := by
        rcases x with ⟨i|z,j⟩
        · rw [cell,slabCell]
          split
          · exact Or.inr rfl
          · exact Or.inl rfl
        · exact Or.inr rfl
      rw [List.filterMap_cons,List.filterMap_cons,List.length_cons]
      cases ha : (cell M x).1 <;> cases hb : (cell M x).2 <;>
        simp [ha,hb] at h ⊢ <;> omega
  apply (aux (places s Z)).trans
  have eq : (order s Z).length = s.card + Z.card := by simp [order]
  rw [places,List.length_product,eq,List.length_finRange,Nat.mul_comm]
  exact Nat.mul_le_mul_left n (by omega)

end UMP.Cover.Lines
