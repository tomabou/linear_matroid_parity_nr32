import UMP.CoverVector

/-!
# Arbitrary guard directions and exact subspace covers

Use one nontrivial linear combination of each selected pair as a
generator. Membership in its span is equivalent to vanishing singleton
coordinates and alignment in every selected two-row block.

Conversely, every subspace meeting all pairs with dimension at most
the size of an independent selection admits such a description.
-/

namespace UMP.Cover.Lines
open Dictionary Augment Module Submodule

variable {F : Type} [Field F] {n r : ℕ} {A : PairMatrix F r n}
    {s : Selection n} {Z : Finset (Fin r)} {v : ↥s → F × F} {w : Fin n → F × F}

def combine (A : PairMatrix F r n) (j : Fin n) (u : F × F) : Fin r → F :=
  u.1 • (fun i => A i (j,false)) + u.2 • (fun i => A i (j,true))

def lineSpan (A : PairMatrix F r n) (v : ↥s → F × F) :=
  Submodule.span F (Set.range fun i : ↥s => combine A i.val (v i))

theorem generator (A : PairMatrix F r n) (v : ↥s → F × F) (i : ↥s) :
    combine A i.val (v i) ∈ lineSpan A v :=
  subset_span ⟨i,rfl⟩

theorem lineRank (hs : Independent A s) (hv : ∀ i, NZ (v i)) :
    finrank F (lineSpan A v) = s.card := by
  have hi := independent_combinations hs (fun i => (v i).1) (fun i => (v i).2) hv
  have he := finrank_span_eq_card hi
  rw [Fintype.card_coe] at he
  exact he

private theorem proportional {u t : F × F} (hu : NZ u) (h : Aligned u t) :
    ∃ k : F, t.1 = k * u.1 ∧ t.2 = k * u.2 := by
  unfold Aligned at h
  rcases hu with ha | hb
  · refine ⟨t.1 / u.1,(div_mul_cancel₀ _ ha).symm,?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff ha,mul_comm,h,mul_comm]
  · refine ⟨t.2 / u.2,?_,(div_mul_cancel₀ _ hb).symm⟩
    rw [div_mul_eq_mul_div,eq_div_iff hb,mul_comm,← h,mul_comm]

theorem coordinates (h : Completed A s Z) (j : Fin n) (u : F × F) (x : Index s Z) :
    h.basis.equivFun (combine A j u) x =
      fundamental h x (j,false) * u.1 + fundamental h x (j,true) * u.2 := by
  simp only [combine,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    fundamental,Matrix.of_apply]
  rw [mul_comm u.1,mul_comm u.2]

noncomputable def pairCoords (h : Completed A s Z) (x : Fin r → F) (i : ↥s) : F × F :=
  (h.basis.equivFun x (.inl (i,false)),h.basis.equivFun x (.inl (i,true)))

theorem lineSpan_mem_iff (h : Completed A s Z) (hv : ∀ i, NZ (v i)) (x : Fin r → F) :
    x ∈ lineSpan A v ↔ (∀ z : ↥Z, h.basis.equivFun x (.inr z) = 0) ∧
      ∀ i : ↥s, Aligned (v i) (pairCoords h x i) := by
  constructor
  · intro hx
    change x ∈ Submodule.span F _ at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      constructor
      · intro z
        rw [coordinates,unit_column h (j,false),unit_column h (j,true)]
        simp
      · intro i
        simp only [Aligned,pairCoords,coordinates,unit_column h (j,false),
          unit_column h (j,true)]
        by_cases he : j = i
        · subst j
          simp [mul_comm]
        · simp [he]
    | zero => simp [Aligned,pairCoords]
    | add x y _ _ hx hy =>
      constructor
      · intro z
        rw [map_add,Pi.add_apply,hx.1 z,hy.1 z,add_zero]
      · intro i
        have a := hx.2 i
        have b := hy.2 i
        simp only [Aligned,pairCoords,map_add,Pi.add_apply] at a b ⊢
        rw [mul_add,mul_add,a,b]
    | smul c x _ hx =>
      constructor
      · intro z
        rw [map_smul,Pi.smul_apply,hx.1 z,smul_zero]
      · intro i
        have a := hx.2 i
        simp only [Aligned,pairCoords,map_smul,Pi.smul_apply,smul_eq_mul] at a ⊢
        linear_combination c * a
  · rintro ⟨hz,hi⟩
    rw [← h.basis.sum_repr x,Fintype.sum_sum_type,Fintype.sum_prod_type]
    apply Submodule.add_mem
    · apply Submodule.sum_mem
      intro i _
      obtain ⟨k,hk,hl⟩ := proportional (hv i) (hi i)
      simp only [pairCoords,Basis.equivFun_apply] at hk hl
      rw [Fintype.sum_bool,hk,hl,add_comm,← smul_smul,← smul_smul,← smul_add]
      apply Submodule.smul_mem
      rw [h.basis_apply,h.basis_apply]
      exact generator A v i
    · apply Submodule.sum_mem
      intro z _
      have he := hz z
      rw [Basis.equivFun_apply] at he
      rw [he,zero_smul]
      exact Submodule.zero_mem _

theorem combine_mem_iff (h : Completed A s Z) (hv : ∀ i, NZ (v i))
    (j : Fin n) (u : F × F) :
    combine A j u ∈ lineSpan A v ↔
      (∀ z, single (fundamental h) z j u = 0) ∧
      ∀ i, Aligned (v i) (act (block (fundamental h) i j) u) := by
  rw [lineSpan_mem_iff h hv]
  simp only [pairCoords,coordinates,single,act,block]

theorem hits_iff (h : Completed A s Z) (hv : ∀ i, NZ (v i)) (j : Fin n) :
    Hits A (lineSpan A v) j ↔ ∃ u : F × F, NZ u ∧
      (∀ z, single (fundamental h) z j u = 0) ∧
      ∀ i, Aligned (v i) (act (block (fundamental h) i j) u) := by
  constructor
  · rintro ⟨a,b,hn,hm⟩
    exact ⟨(a,b),hn,(combine_mem_iff h hv j _).mp hm⟩
  · rintro ⟨u,hn,hu⟩
    exact ⟨u.1,u.2,hn,(combine_mem_iff h hv j u).mpr hu⟩

theorem valid_iff (h : Completed A s Z) :
    Valid (fundamental h) v w ↔ (∀ i, NZ (v i)) ∧ (∀ j, NZ (w j)) ∧
      ∀ j, combine A j (w j) ∈ lineSpan A v := by
  constructor
  · rintro ⟨hv,hw,hz,hi⟩
    exact ⟨hv,hw,fun j => (combine_mem_iff h hv j _).mpr ⟨fun z => hz z j,fun i => hi i j⟩⟩
  · rintro ⟨hv,hw,hm⟩
    have he (j) := (combine_mem_iff h hv j _).mp (hm j)
    exact ⟨hv,hw,fun z j => (he j).1 z,fun i j => (he j).2 i⟩

theorem valid_hits (h : Completed A s Z) (hv : Valid (fundamental h) v w) (j : Fin n) :
    Hits A (lineSpan A v) j := by
  obtain ⟨_,hw,hm⟩ := (valid_iff h).mp hv
  exact ⟨(w j).1,(w j).2,hw j,hm j⟩

theorem optimal (h : Completed A s Z) (hv : Valid (fundamental h) v w) : Optimal A s := by
  refine ⟨h.independent,fun t ht => ?_⟩
  rw [← lineRank h.independent hv.1]
  exact bound ht (fun j _ => valid_hits h hv j)

theorem represent (h : Completed A s Z) (U : Submodule F (Fin r → F))
    (hr : finrank F U ≤ s.card) (hc : ∀ j, Hits A U j) :
    ∃ v w, Valid (fundamental h) v w ∧ lineSpan A v = U := by
  unfold Hits at hc
  choose a b hab using hc
  let f := fun j => (a j,b j)
  let g := fun i : ↥s => f i.val
  have hg (i) : NZ (g i) := (hab i.val).1
  have hs : lineSpan A g ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (hab i.val).2
  have he : lineSpan A g = U := Submodule.eq_of_le_of_finrank_le hs
    (hr.trans_eq (lineRank h.independent hg).symm)
  refine ⟨g,f,(valid_iff h).mpr ⟨hg,fun j => (hab j).1,?_⟩,he⟩
  rw [he]
  exact fun j => (hab j).2

theorem exists_valid_iff (h : Completed A s Z) :
    (∃ v w, Valid (fundamental h) v w) ↔
      ∃ U : Submodule F (Fin r → F), finrank F U ≤ s.card ∧ ∀ j, Hits A U j := by
  constructor
  · rintro ⟨v,w,hv⟩
    exact ⟨lineSpan A v,(lineRank h.independent hv.1).le,valid_hits h hv⟩
  · rintro ⟨U,hr,hc⟩
    obtain ⟨v,w,hv,_⟩ := represent h U hr hc
    exact ⟨v,w,hv⟩

end UMP.Cover.Lines
