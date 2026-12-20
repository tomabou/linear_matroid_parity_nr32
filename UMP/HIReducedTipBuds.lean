import UMP.HIReducedTipEliminate

/-!
# Maximal positive cuts and external auxiliary vertices

An inherited tip and bud may cross several nested cuts. Only the maximal
cuts appear in the bijection with the actual external vertices.
-/

namespace UMP.HI.Reverse
open Frozen Finset

variable {V : Type} {D : Chart V} {P : Finset (V × V)}
    {e : V × V} {H : Finset V} {v : V}

/-- The retained pair set, with no reference to the order of the log. -/
structure ExternalBuds (D : Chart V) (P : Finset (V × V)) : Prop where
  tree : D.Laminar
  split : ∀ H ∈ D.cuts, Chart.TipCut P H
  useful : ∀ e ∈ P, ∃ H ∈ D.cuts, Cross H e
  unique : ∀ e ∈ P, ∀ f ∈ P, e.2 = f.2 → e = f

namespace ExternalBuds

def Boundary (P : Finset (V × V)) (H : Finset V) (v : V) : Prop :=
  ∃ e ∈ P, e.1 ∈ H ∧ e.2 ∉ H ∧ v = e.2

def External (D : Chart V) (P : Finset (V × V)) (v : V) : Prop :=
  (∃ e ∈ P, v = e.1 ∨ v = e.2) ∧ ∀ H ∈ D.cuts, D.Top H → v ∉ H

theorem unique_split (b : ExternalBuds D P) (m : H ∈ D.cuts) :
    ∃! e, e ∈ P ∧ Cross H e := by
  obtain ⟨e,he,l,r,other⟩ := b.split H m
  exact ⟨e,⟨he,fun h => r (h.mp l)⟩,fun q h => by_contra fun ne => h.2 (other q h.1 ne)⟩

theorem unique_boundary (b : ExternalBuds D P) (m : H ∈ D.cuts) :
    ∃! v, Boundary P H v := by
  obtain ⟨e,he,l,r,other⟩ := b.split H m
  refine ⟨e.2,⟨e,he,l,r,rfl⟩,?_⟩
  rintro v ⟨q,hq,t,u,rfl⟩
  have eq : q = e := by_contra fun ne => u ((other q hq ne).mp t)
  exact congrArg Prod.snd eq

theorem bud_inside (b : ExternalBuds D P) (m : H ∈ D.cuts) (he : e ∈ P)
    (inside : e.2 ∈ H) : e.1 ∈ H := by
  obtain ⟨q,_,_,out,other⟩ := b.split H m
  exact (other e he (fun eq => out (eq ▸ inside))).mpr inside

theorem tip_inside (b : ExternalBuds D P) (he : e ∈ P) :
    ∃ H ∈ D.cuts, e.1 ∈ H := by
  obtain ⟨H,m,cross⟩ := b.useful _ he
  exact ⟨H,m,by_contra fun out => cross ⟨fun l => (out l).elim,b.bud_inside m he⟩⟩

theorem top_over (m : H ∈ D.cuts) : ∃ K ∈ D.cuts, D.Top K ∧ H ⊆ K := by
  classical
  let T := D.cuts.filter fun K => H ⊆ K
  have ne : T.Nonempty := ⟨H,mem_filter.mpr ⟨m,Subset.rfl⟩⟩
  obtain ⟨K,mK,large⟩ := T.exists_max_image Finset.card ne
  obtain ⟨mem,sub⟩ := mem_filter.mp mK
  exact ⟨K,mem,fun J mJ s => eq_of_subset_of_card_le s
    (large J (mem_filter.mpr ⟨mJ,Subset.trans sub s⟩)),sub⟩

theorem outside (a : External D P v) (m : H ∈ D.cuts) : v ∉ H := by
  obtain ⟨K,mK,t,sub⟩ := top_over m
  exact fun l => a.2 K mK t (sub l)

theorem external (b : ExternalBuds D P) (m : H ∈ D.cuts) (top : D.Top H)
    (h : Boundary P H v) : External D P v := by
  obtain ⟨e,he,t,u,rfl⟩ := h
  refine ⟨⟨e,he,.inr rfl⟩,?_⟩
  intro K mK _ inside
  rcases b.tree H m K mK _ t (b.bud_inside mK he inside) with hk|kh
  · exact u ((top K mK hk).symm ▸ inside)
  · exact u (kh inside)

theorem bijective (b : ExternalBuds D P) (a : External D P v) :
    ∃! H, H ∈ D.cuts ∧ D.Top H ∧ Boundary P H v := by
  obtain ⟨e,he,eq⟩ := a.1
  obtain ⟨H,m,l⟩ := b.tip_inside he
  have same : v = e.2 := eq.resolve_left fun eq => outside a m (eq.symm ▸ l)
  subst v
  obtain ⟨K,mK,t,sub⟩ := top_over m
  refine ⟨K,⟨mK,t,e,he,sub l,outside a mK,rfl⟩,?_⟩
  rintro J ⟨mJ,u,f,hf,inside,_,eq⟩
  have same := b.unique e he f hf eq
  subst f
  rcases b.tree J mJ K mK _ inside (sub l) with jk|kj
  · exact u K mK jk
  · exact (t J mJ kj).symm

theorem characterization (b : ExternalBuds D P) :
    External D P v ↔ ∃ H ∈ D.cuts, D.Top H ∧ Boundary P H v :=
  ⟨fun h => (b.bijective h).exists,fun ⟨_,m,t,h⟩ => b.external m t h⟩

/-- Cardinalities agree on vertices, including when several cuts
inherit the same bud. This equivalence is for proof and indexing only. -/
noncomputable def equiv (b : ExternalBuds D P) :
    {H // H ∈ D.cuts ∧ D.Top H} ≃ {v // External D P v} where
  toFun H := ⟨(b.unique_boundary H.2.1).choose,
    b.external H.2.1 H.2.2 (b.unique_boundary H.2.1).choose_spec.left⟩
  invFun v := ⟨(b.bijective v.2).choose,(b.bijective v.2).choose_spec.left.left,
    (b.bijective v.2).choose_spec.left.right.left⟩
  left_inv H := by
    let h := b.unique_boundary H.2.1
    let ext := b.external H.2.1 H.2.2 h.choose_spec.left
    exact Subtype.ext ((b.bijective ext).choose_spec.right H.1
      ⟨H.2.1,H.2.2,h.choose_spec.left⟩).symm
  right_inv v := by
    let spec := (b.bijective v.2).choose_spec.left
    exact Subtype.ext ((b.unique_boundary spec.left).choose_spec.right v.1 spec.right.right).symm

end ExternalBuds

end UMP.HI.Reverse
