import UMP.HIReverseNames
import UMP.HIStampLabels

/-!
# Transporting the selected endpoints into the stopped state

Push the support and the row and column maps into the ambient search
space. This keeps the chart, stamps and cuts on their original names.
The edge degree at an unselected address is zero.
-/

namespace UMP.HI.Reverse
open Frozen Dictionary Finset Model

variable {U V ι F : Type}

def send (e : U → V) := Prod.map e e

theorem send_inj {e : U → V} (h : Function.Injective e) : Function.Injective (send e) := by
  intro x y he
  exact Prod.ext (h (congrArg Prod.fst he)) (h (congrArg Prod.snd he))

def place {e : U → V} (he : Function.Injective e) (L : Frozen.Selection U ι) :
    Frozen.Selection V ι where
  row i := e (L.row i)
  col i := e (L.col i)
  row_injective := he.comp L.row_injective
  col_injective := he.comp L.col_injective
  disjoint i j h := L.disjoint i j (he h)

theorem place_minor {e : U → V} (he : Function.Injective e) (L : Frozen.Selection U ι)
    (B : V → V → F) : (place he L).minor B = L.minor (fun i j => B (e i) (e j)) := rfl

variable [DecidableEq V]

def push (e : U → V) (S : Support U) : Support V where
  vertices := S.vertices.image e
  singles := S.singles.image e
  real := S.real.image (send e)
  dummy := S.dummy.image (send e)

theorem place_vertices [Fintype ι] [DecidableEq U] {e : U → V}
    (he : Function.Injective e) (L : Frozen.Selection U ι) :
    (place he L).vertices = L.vertices.image e := by
  simp [Frozen.Selection.vertices,place,image_union,image_image,Function.comp_def]

theorem push_covers [DecidableEq U] {e : U → V} (he : Function.Injective e)
    {S : Support U} (hs : S.Covers) : (push e S).Covers := by
  intro x
  by_cases hx : x ∈ Set.range e
  · obtain ⟨y,rfl⟩ := hx
    have hh (s : Finset U) : hit (s.image e) (e y) = hit s y := by
      simp [hit,he.eq_iff]
    have hd (s : Finset (U × U)) : degree (s.image (send e)) (e y) = degree s y := by
      rw [degree,sum_image (send_inj he).injOn,degree]
      simp [send,he.eq_iff]
    simpa only [push,hh,hd] using hs y
  · have hn (y : U) : x ≠ e y := fun h => hx ⟨y,h.symm⟩
    have hh (s : Finset U) : hit (s.image e) x = 0 := by
      have h : x ∉ s.image e := fun hm => by
        obtain ⟨y,_,hy⟩ := mem_image.mp hm
        exact hn y hy.symm
      simp [hit,h]
    have hd (s : Finset (U × U)) : degree (s.image (send e)) x = 0 := by
      rw [degree,sum_image (send_inj he).injOn]
      simp [send,hn]
    simp [push,hh,hd]

variable {n r : ℕ} {s t : UMP.Selection n} {Z W : Finset (Fin r)}
    {E : Origin n r → V} {ps : List (Pivot V)}

def pairs (ps : List (Pivot V)) := (ps.map Frame.Named).toFinset

theorem mem_pairs {z : V × V} : z ∈ pairs ps ↔ ∃ p ∈ ps, Frame.Named p = z := by
  rw [pairs,List.mem_toFinset,List.mem_map]

omit [DecidableEq V] in
theorem named_pair (E : Origin n r → V) (ps : List (Pivot V)) (i : Fin ps.length) :
    send (names E ps) (dummyPair i) = Frame.Named (ps.get i) := by
  cases h : ps[i.val].tipRow <;> simp [dummyPair,extra,send,names,side,Frame.Named,h]

variable (a : ↥(removed s t Z W) ≃ Fresh s t)

def chosen (E : Origin n r → V) (ps : List (Pivot V)) :=
  push (names E ps) (support a (side ps))

theorem dummy_eq : (chosen a E ps).dummy = pairs ps := by
  change (univ.image dummyPair).image (send (names E ps)) = _
  rw [image_image]
  ext z
  simp only [mem_image,mem_univ,true_and,Function.comp_apply,named_pair,mem_pairs]
  constructor
  · exact fun ⟨i,hi⟩ => ⟨_,ps.get_mem i,hi⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨i,he⟩

theorem chosen_counts (he : Function.Injective (names E ps)) :
    (chosen a E ps).singles.card = (Z \ W).card ∧
    (chosen a E ps).real.card = distance s t := by
  simp only [chosen,push,card_image_of_injective _ he,card_image_of_injective _ (send_inj he),
    single_count,real_count,and_self]

theorem chosen_vertices (he : Function.Injective (names E ps)) :
    (place he (Dictionary.view a (side ps))).vertices = (chosen a E ps).vertices :=
  place_vertices he _

end UMP.HI.Reverse
