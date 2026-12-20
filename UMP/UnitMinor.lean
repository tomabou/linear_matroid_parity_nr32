import UMP.UnitPhase
import UMP.DictionaryRun
import UMP.RootScan

/-!
# Testing a new pair in at most three scans of the remaining singleton rows

A nonzero two-by-two cross product is necessary and sufficient. This
links the scalar root scan to the actual fundamental matrix, and identifies
the two singleton indices removed by a successful pivot.
-/

namespace UMP.UnitPhase
open UMP.Dictionary UMP.Augment Finset

private noncomputable def two {ι : Type} [Fintype ι] (a b : ι) (h : a ≠ b)
    (hc : Fintype.card ι = 2) : Fin 2 ≃ ι :=
  Equiv.ofBijective (fun i => if i = 0 then a else b) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [hc]⟩
    intro i j he
    dsimp at he
    split at he <;> split at he <;> first | contradiction | omega | exact absurd he.symm h)

private theorem two_zero {ι : Type} [Fintype ι] {a b : ι} (h : a ≠ b)
    (hc : Fintype.card ι = 2) : two a b h hc 0 = a := rfl

private theorem two_one {ι : Type} [Fintype ι] {a b : ι} (h : a ≠ b)
    (hc : Fintype.card ι = 2) : two a b h hc 1 = b := rfl

variable {F : Type} [Field F] {r n : ℕ} {A : PairMatrix F r n}
  {s : Selection n} {i : Fin n} {Z W : Finset (Fin r)}

private noncomputable def orderNew (hi : i ∉ s) : Fin 2 ≃ Fresh s (insert i s) :=
  let p : ↥(insert i s \ s) := ⟨i,mem_sdiff.mpr ⟨mem_insert_self _ _,hi⟩⟩
  two (p,false) (p,true) (by simp)
    (by
      have he : insert i s \ s = {i} := by
        ext j
        by_cases e : j = i
        · subst j; simp [hi]
        · simp [e]
      simp [Fresh,he])

noncomputable def residual (h : Completed A s Z) (i : Fin n) (a : Bool) (z : ↥Z) : F :=
  fundamental h (.inr z) (i,a)

abbrev Hit (h : Completed A s Z) (i : Fin n) :=
  Root.Cross (residual h i false) (residual h i true)

private theorem det_pair (h : Completed A s Z)
    (e : ↥(removed s (insert i s) Z W) ≃ Fresh s (insert i s))
    (a : Fin 2 ≃ ↥(removed s (insert i s) Z W)) (x y : ↥Z)
    (hx : (a 0).val = .inr x) (hy : (a 1).val = .inr y)
    (h0 : name (e (a 0)) = (i,false)) (h1 : name (e (a 1)) = (i,true)) :
    (minor h e).det ≠ 0 ↔ Hit h i x y := by
  rw [← Matrix.det_submatrix_equiv_self a, Matrix.det_fin_two, sub_ne_zero]
  simp only [minor, Matrix.submatrix_apply, Function.comp_apply, hx, hy, h0, h1]
  unfold Hit Root.Cross residual
  rw [mul_comm (fundamental h (.inr x) (i,true))]

def drop (Z : Finset (Fin r)) (x y : ↥Z) := (Z.erase x.val).erase y.val

theorem hit_step (h : Completed A s Z) (hi : i ∉ s) {x y : ↥Z}
    (hxy : Hit h i x y) : Step h (insert i s) (drop Z x y) := by
  have ne : y.val ≠ x.val := by
    intro he
    obtain rfl := Subtype.ext he
    exact hxy rfl
  let W := drop Z x y
  have hw : W ⊆ Z := (erase_subset _ _).trans (erase_subset _ _)
  have hwy : y.val ∈ Z.erase x.val := mem_erase.mpr ⟨ne,y.property⟩
  have hc : (Z \ W).card = 2 := by
    rw [card_sdiff_of_subset hw]
    unfold W drop
    rw [card_erase_of_mem hwy, card_erase_of_mem x.property]
    have hb := card_pos.mpr (show (Z.erase x.val).Nonempty from ⟨_,hwy⟩)
    rw [card_erase_of_mem x.property] at hb
    omega
  let X : ↥(removed s (insert i s) Z W) := ⟨.inr x,by simp [W,drop]⟩
  let Y : ↥(removed s (insert i s) Z W) := ⟨.inr y,by simp [W,drop]⟩
  have hne : X ≠ Y := fun he => ne (congrArg Subtype.val
    (Sum.inr.inj (congrArg Subtype.val he)).symm)
  have hcard : Fintype.card ↥(removed s (insert i s) Z W) = 2 := by
    rw [Fintype.card_coe, removal_count, hc, sdiff_eq_empty_iff_subset.mpr (subset_insert i s)]
    simp
  let a := two X Y hne hcard
  let e := a.symm.trans (orderNew hi)
  refine ⟨⟨hw,e,?_⟩, hc⟩
  apply (det_pair h e a x y rfl rfl ?_ ?_).mpr hxy
  · rw [show e (a 0) = orderNew hi 0 by simp [e]]
    rfl
  · rw [show e (a 1) = orderNew hi 1 by simp [e]]
    rfl

theorem unit_minor (h : Completed A s Z) (hi : i ∉ s) :
    Independent A (insert i s) ↔ ∃ x y : ↥Z, Hit h i x y := by
  constructor
  · intro ht
    obtain ⟨W,⟨⟨⟨_,e,hd⟩,_⟩,_⟩⟩ := shortest_minor h (accepted hi ht).1
    let a := (orderNew hi).trans e.symm
    have sing (j : Fin 2) : ∃ x : ↥Z, (a j).val = .inr x := by
      have hm := (a j).property
      cases hz : (a j).val with
      | inl p =>
        rw [hz, removed_real] at hm
        exact False.elim (hm (mem_insert_of_mem p.1.property))
      | inr x => exact ⟨x,rfl⟩
    obtain ⟨x,hx⟩ := sing 0
    obtain ⟨y,hy⟩ := sing 1
    refine ⟨x,y,(det_pair h e a x y hx hy ?_ ?_).mp hd⟩
    · rw [show e (a 0) = orderNew hi 0 by simp [a]]
      rfl
    · rw [show e (a 1) = orderNew hi 1 by simp [a]]
      rfl
  · rintro ⟨x,y,c⟩
    exact (hit_step h hi c).gain.1

/-- Computable once the two residual columns have been materialized. -/
def detect [DecidableEq F] (Z : Finset (Fin r)) (c d : ↥Z → F) :=
  Root.scan (Z.attach.sort (· ≤ ·)) c d id

theorem detect_spec [DecidableEq F] (h : Completed A s Z) (hi : i ∉ s) :
    match detect Z (residual h i false) (residual h i true) with
    | none => ¬Independent A (insert i s)
    | some (x,y) => Step h (insert i s) (drop Z x y) := by
  have hs := Root.scan_spec (Z.attach.sort (· ≤ ·)) (by intro; simp)
    (residual h i false) (residual h i true) id
  unfold detect
  cases he : Root.scan (Z.attach.sort (· ≤ ·)) (residual h i false) (residual h i true) id with
  | none =>
    rw [he] at hs
    intro ht
    obtain ⟨x,y,c⟩ := (unit_minor h hi).mp ht
    exact hs ⟨x,y,c,by intro e; change x = y at e; subst y; exact c rfl⟩
  | some a =>
    obtain ⟨x,y⟩ := a
    rw [he] at hs
    exact hit_step h hi (x := x) (y := y) hs.1

end UMP.UnitPhase
