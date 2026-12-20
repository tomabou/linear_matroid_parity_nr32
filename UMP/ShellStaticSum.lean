import UMP.HIShellIndexForest

/-! # Combining genuine stage bases on a common set of physical coordinates

A stage may have several kinds of supports, each described by its own
target predicate. Selected witnesses are actual sets of pair identifiers.
-/

namespace UMP.HI.Face.Stair.Layout
open Finset

variable {n : ℕ} {W X F : Type} [Field F]

structure StageBasis (x : Selection n → W → F) (U : Selection n) (j : ℕ)
    (target : Selection n → Prop) (l : List (Selection n)) : Prop where
  genuine : ∀ R ∈ l, R ⊆ U ∧ R.card = j
  independent : LinearIndependent F (fun i : Fin l.length => x (l.get i))
  sparse : ∀ R ∈ l, ∃ i k : W, ∀ z, x R z ≠ 0 → z = i ∨ z = k
  span : ∀ R : Selection n, R ⊆ U → R.card = j → target R →
    x R ∈ Submodule.span F {z | ∃ S ∈ l, S ⊆ U ∧ S.card = j ∧ x S = z}

variable {x y : Selection n → W → F} {U V : Selection n} {j k : ℕ}
    {l m : List (Selection n)} {A B C : Selection n → Prop}

theorem Forest.Sound.stageBasis [DecidableEq W] {a : Forest W X F n}
    (h : a.Sound x U j) : StageBasis x U j (fun _ => True) a.records := by
  refine ⟨h.genuine,h.independent,?_,fun R sub len _ => h.span R sub len⟩
  intro R mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  obtain ⟨c,eq⟩ := (h.real p hp).2.2
  refine ⟨p.src,p.dst,fun z nz => ?_⟩
  by_contra! out
  apply nz
  rw [eq,Pi.smul_apply,Forest.dir,Shell.TreeBasis.support p ⟨out.1.symm,out.2.symm⟩,
    smul_zero]


namespace StageBasis

private theorem vanishes (z : W) (hz : ∀ R ∈ l, x R z = 0) {w : W → F}
    (m : w ∈ Submodule.span F (Set.range fun i : Fin l.length => x (l.get i))) :
    w z = 0 := by
  induction m using Submodule.span_induction with
  | mem u e =>
    obtain ⟨i,rfl⟩ := e
    exact hz _ (List.get_mem l i)
  | zero => rfl
  | add u v _ _ ih jh => rw [Pi.add_apply,ih,jh,zero_add]
  | smul a u _ ih => rw [Pi.smul_apply,ih,smul_zero]

private theorem disjoint_span
    (sep : ∀ R ∈ l, ∀ S ∈ m, ∀ z, x R z ≠ 0 → x S z = 0) :
    Disjoint (Submodule.span F (Set.range fun i : Fin l.length => x (l.get i)))
      (Submodule.span F (Set.range fun i : Fin m.length => x (m.get i))) := by
  apply Submodule.disjoint_def.mpr
  intro w left right
  funext z
  by_cases h : ∃ R ∈ l, x R z ≠ 0
  · obtain ⟨R,mR,ne⟩ := h
    exact vanishes z (fun S mS => sep R mR S mS z ne) right
  · push Not at h
    exact vanishes z h left

private theorem join_independent
    (hl : LinearIndependent F (fun i : Fin l.length => x (l.get i)))
    (hm : LinearIndependent F (fun i : Fin m.length => x (m.get i)))
    (sep : ∀ R ∈ l, ∀ S ∈ m, ∀ z, x R z ≠ 0 → x S z = 0) :
    LinearIndependent F (fun i : Fin (l ++ m).length => x ((l ++ m).get i)) := by
  let e : (Fin l.length ⊕ Fin m.length) ≃ Fin (l ++ m).length :=
    finSumFinEquiv.trans (finCongr List.length_append.symm)
  rw [← linearIndependent_equiv e]
  have eq : (fun i : Fin (l ++ m).length => x ((l ++ m).get i)) ∘ e =
      Sum.elim (fun i : Fin l.length => x (l.get i))
        (fun i : Fin m.length => x (m.get i)) := by
    funext i
    cases i with
    | inl i =>
      change x ((l ++ m)[i.val]'(by simp;omega)) = x (l[i.val])
      rw [List.getElem_append_left i.isLt]
    | inr i =>
      change x ((l ++ m)[l.length+i.val]'(by simp)) = x (m[i.val])
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp
  rw [eq]
  exact hl.sum_type hm (disjoint_span sep)

/-- Every nonzero target comes from one summand. The component rule is
checked on the support itself, before any change of basis. -/
theorem append (a : StageBasis x U j A l) (b : StageBasis x U j B m)
    (sep : ∀ R ∈ l, ∀ S ∈ m, ∀ z, x R z ≠ 0 → x S z = 0)
    (locate : ∀ R : Selection n, R ⊆ U → R.card = j → C R → x R ≠ 0 → A R ∨ B R) :
    StageBasis x U j C (l ++ m) := by
  refine ⟨?_,join_independent a.independent b.independent sep,?_,?_⟩
  · intro R mem
    exact (List.mem_append.mp mem).elim (a.genuine R) (b.genuine R)
  · intro R mem
    exact (List.mem_append.mp mem).elim (a.sparse R) (b.sparse R)
  · intro R sub num hit
    by_cases zero : x R = 0
    · rw [zero]
      exact Submodule.zero_mem _
    rcases locate R sub num hit zero with ha|hb
    · refine Submodule.span_mono ?_ (a.span R sub num ha)
      rintro _ ⟨S,mS,data⟩
      exact ⟨S,List.mem_append_left _ mS,data⟩
    · refine Submodule.span_mono ?_ (b.span R sub num hb)
      rintro _ ⟨S,mS,data⟩
      exact ⟨S,List.mem_append_right _ mS,data⟩

/-- Store only selected child witnesses lifted by a fixed prefix. Other
targets may use different supports outside this child. The coordinate
space stays the same, and the projective factors can depend on witnesses. -/
theorem inherit_prefix (a : StageBasis y V j A l) (P : Selection n)
    (sub : P ∪ V ⊆ U) (sep : Disjoint P V)
    (real : ∀ R ∈ l, ∃ u : Fˣ, x (P ∪ R) = u • y R)
    (locate : ∀ R : Selection n, R ⊆ U → R.card = P.card + j → C R → x R ≠ 0 →
      ∃ S : Selection n, S ⊆ V ∧ S.card = j ∧ A S ∧ ∃ c : F, x R = c • y S) :
    StageBasis x U (P.card + j) C (l.map (fun R => P ∪ R)) := by
  let f := fun R : Selection n => P ∪ R
  have ok (R) (m : R ∈ l) : f R ⊆ U ∧ (f R).card = P.card + j := by
    obtain ⟨inside,cnt⟩ := a.genuine R m
    exact ⟨(union_subset_union (Subset.refl _) inside).trans sub,
      (card_union_of_disjoint (sep.mono_right inside)).trans (by rw [cnt])⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro R mem
    obtain ⟨S,mS,rfl⟩ := List.mem_map.mp mem
    exact ok S mS
  · let e : Fin (l.map f).length ≃ Fin l.length := finCongr (List.length_map f)
    have transform (i : Fin (l.map f).length) :
        ∃ c : Fˣ, x ((l.map f).get i) = c • y (l.get (e i)) := by
      have hi : i.val < l.length := by simpa using i.isLt
      obtain ⟨c,hc⟩ := real _ (List.getElem_mem hi)
      refine ⟨c,?_⟩
      rw [List.get_eq_getElem,List.get_eq_getElem]
      simp only [List.getElem_map]
      exact hc
    choose c hc using transform
    change LinearIndependent F (fun i : Fin (l.map f).length => x ((l.map f).get i))
    rw [funext hc]
    exact (a.independent.comp e e.injective).units_smul c
  · intro R mem
    obtain ⟨S,mS,rfl⟩ := List.mem_map.mp mem
    obtain ⟨u,eq⟩ := real _ mS
    obtain ⟨i,k,h⟩ := a.sparse _ mS
    refine ⟨i,k,fun z nz => h z (fun zero => nz ?_)⟩
    rw [eq,Pi.smul_apply,zero,smul_zero]
  · let M := Submodule.span F {z | ∃ S ∈ l.map f, S ⊆ U ∧ S.card = P.card + j ∧ x S = z}
    have le : Submodule.span F {z | ∃ S ∈ l, S ⊆ V ∧ S.card = j ∧ y S = z} ≤ M := by
      apply Submodule.span_le.mpr
      rintro _ ⟨S,mS,_,_,rfl⟩
      obtain ⟨u,eq⟩ := real S mS
      have mem : x (P ∪ S) ∈ M := Submodule.subset_span
        ⟨f S,List.mem_map_of_mem mS,(ok S mS).1,(ok S mS).2,rfl⟩
      rw [eq] at mem
      simpa using M.smul_mem (↑u⁻¹ : F) mem
    intro R inc num hit
    by_cases z : x R = 0
    · rw [z]
      exact Submodule.zero_mem _
    obtain ⟨S,hs,ns,hs',c,eq⟩ := locate R inc num hit z
    rw [eq]
    exact M.smul_mem _ (le (a.span S hs ns hs'))

end StageBasis

/-- A forest need only expand the designated component. Independence
excludes storing a record from the discarded (zeroed) part. -/
theorem Forest.Sound.component [DecidableEq W] [DecidablePred A] {a : Forest W X F n}
    (h : a.Sound (fun R => if A R then x R else 0) U j) :
    StageBasis x U j A a.records := by
  let y := fun R => if A R then x R else 0
  have real : ∀ R ∈ a.records, ∃ u : Fˣ, x (∅ ∪ R) = u • y R := by
    intro R mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    have ok : A (a.records.get i) := by
      by_contra fail
      apply h.independent.ne_zero i
      exact ite_eq_right fail
    exact ⟨1,by simp only [empty_union,one_smul,y,ite_eq_left ok]⟩
  have loc : ∀ R : Selection n, R ⊆ U → R.card = (∅ : Selection n).card + j →
      A R → x R ≠ 0 → ∃ S : Selection n, S ⊆ U ∧ S.card = j ∧ True ∧
        ∃ c : F, x R = c • y S := by
    intro R inc num hit _
    exact ⟨R,inc,by simpa using num,trivial,1,by simp [y,hit]⟩
  simpa using h.stageBasis.inherit_prefix ∅ (by simp) (by simp) real loc

namespace StageBasis

theorem empty (dead : ∀ R : Selection n, R ⊆ U → R.card = j → C R → x R = 0) :
    StageBasis x U j C [] := by
  refine ⟨by simp,linearIndependent_empty_type (ι := Fin 0),by simp,?_⟩
  intro R sub num hit
  rw [dead R sub num hit]
  exact Submodule.zero_mem _

/-- One actual terminal supplies all multiples of its axis. -/
theorem singleton (S : Selection n) (sub : S ⊆ U) (num : S.card = j)
    (i : W) (nz : x S i ≠ 0) (onlyS : ∀ z, z ≠ i → x S z = 0)
    (axis : ∀ R : Selection n, R ⊆ U → R.card = j → C R → ∀ z, z ≠ i → x R z = 0) :
    StageBasis x U j C [S] := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R mR
    rw [List.mem_singleton.mp mR]
    exact ⟨sub,num⟩
  · apply (linearIndependent_unique_iff (ι := Fin 1)).mpr
    exact fun eq => nz (congrFun (show x S = 0 from eq) i)
  · intro R mR
    rw [List.mem_singleton.mp mR]
    exact ⟨i,i,fun z ne => .inl (by_contra fun diff => ne (onlyS z diff))⟩
  · intro R inc len hit
    have eq : x R = (x R i / x S i) • x S := by
      funext z
      rw [Pi.smul_apply,smul_eq_mul]
      by_cases e : z = i
      · rw [e,div_mul_cancel₀ _ nz]
      · rw [onlyS z e,axis R inc len hit z e,mul_zero]
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S,List.mem_singleton_self _,sub,num,rfl⟩)

/-- Concatenation in the supplied order. For spanning, only nonzero
targets need to have an owner. For independence, the actual selected
records of different owners must have disjoint coordinate supports. -/
theorem assemble {I : Type} (ids : List I) (records : I → List (Selection n))
    (tag : I → Selection n → Prop) (nd : ids.Nodup)
    (basis : ∀ i ∈ ids, StageBasis x U j (tag i) (records i))
    (sep : ∀ i ∈ ids, ∀ k ∈ ids, i ≠ k → ∀ R ∈ records i, ∀ S ∈ records k,
      ∀ z, x R z ≠ 0 → x S z = 0)
    (locate : ∀ R : Selection n, R ⊆ U → R.card = j → C R → x R ≠ 0 →
      ∃ i ∈ ids, tag i R) :
    StageBasis x U j C (ids.flatMap records) := by
  induction ids generalizing C with
  | nil =>
    apply empty
    intro R sub num tar
    by_contra nz
    obtain ⟨i,mem,_⟩ := locate R sub num tar nz
    contradiction
  | cons i ids ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    let belongs := fun R => ∃ k ∈ ids, tag k R
    have rest : StageBasis x U j belongs (ids.flatMap records) :=
      ih tail (fun k m => basis k (List.mem_cons_of_mem _ m))
        (fun k mk w mw => sep k (List.mem_cons_of_mem _ mk) w (List.mem_cons_of_mem _ mw))
        (fun _ _ _ h _ => h)
    rw [List.flatMap_cons]
    apply (basis i List.mem_cons_self).append rest
    · intro R mR S mS
      obtain ⟨k,mk,mem⟩ := List.mem_flatMap.mp mS
      have ne : i ≠ k := fun e => fresh (e.symm ▸ mk)
      exact sep i List.mem_cons_self k (List.mem_cons_of_mem _ mk) ne R mR S mem
    · intro R sub num tar nz
      obtain ⟨k,mk,target⟩ := locate R sub num tar nz
      rcases List.mem_cons.mp mk with e|m
      · exact .inl (e ▸ target)
      · exact .inr ⟨k,m,target⟩

end StageBasis
end UMP.HI.Face.Stair.Layout
