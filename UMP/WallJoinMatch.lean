import UMP.WallJoinNames

/-! # Matching every surviving slot without assuming a successful probe -/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Sum
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s P : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {H C : Wall n r N} {prev : Cache n r N F} {xs : List (Records.Pair n r N F)}
    {d : Plan n r N} {ps : List (Frozen.Pivot (Node n r N))}
variable [Field F] {A : PairMatrix F r n} {h : Completed A s Z}

theorem decoded (v : Valid s Z t j H prev d)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (i : ↥(wallKids s Z t j H)) :
    localSupport (decode s Z t j H d) i.val = d.terminal i.val ∧
    (localSupport (decode s Z t j H d) i.val).card = d.count i.val := by
  have sub (l : ↥(wallKids s Z t j H)) := (v.tip c cut valid l).1
  unfold decode
  rw [c.src.splice_local _ sub i]
  exact ⟨rfl,(v.tip c cut valid i).2.1⟩

theorem decoded_empty (v : Valid s Z t j H prev d)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (i : ↥(wallKids s Z t j H)) :
    localSupport (decode s Z t j H d) i.val = ∅ ↔ d.count i.val = 0 := by
  rw [← card_eq_zero,(decoded v c cut valid i).2]

theorem uncovered_real (v : Valid s Z t j H prev d)
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) {e : Fin n} {b : Bool} (m : e ∈ d.atoms) :
    let P := decode s Z t j H d
    inl (e,b) ∈ Named.uncovered (region s Z t j (s ∆ P))
      (gate s Z t j (s ∆ P) H) (kidGate s Z t j (s ∆ P) H) := by
  intro P
  obtain ⟨mem,out⟩ := directPart_iff.mp (v.1 m)
  obtain ⟨_,a,ha⟩ := mem_filter.mp mem
  have mb := (c.src.real_complete cut e b).mpr ((c.src.real_complete cut e a).mp ha)
  have free (i : ↥(wallKids s Z t j H)) : inl (e,b) ∉ i.val :=
    fun he => out i (mem_filter.mpr ⟨mem_univ _,b,he⟩)
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨?_,mb⟩,free⟩
  apply (c.src.splice_region d.atoms
    (fun i => (v.tip c cut valid i).1) _ free).mp
  rw [region,mem_band,touch_toggle]
  exact .inl ⟨e,m,b,rfl⟩

theorem toLocal (v : Valid s Z t j H prev (extract xs))
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (x : EndSet s Z t j H xs) :
    let P := decode s Z t j H (extract xs)
    ∃ y : Dormant.K s Z t j H P, localName s Z t j H P y.val = physicalName s Z t j H x.val := by
  intro P
  have empty := decoded_empty v c cut valid
  rcases x with ⟨(⟨(e|C),b⟩|(_|_)),m⟩
  · have mem := uncovered_real (b := b) v c cut valid (e := e) m
    refine ⟨⟨inr (some ⟨inl (e,b),mem⟩),?_⟩,rfl⟩
    intro i
    exact (real_ne c (kid_data i.val).1 e b).2
  · change C ∈ wallKids s Z t j H ∧ 0 < (extract xs).count C ∧
        (b = true ∨ lookupTip s Z t j H ∉ C) at m
    let i : ↥(wallKids s Z t j H) := ⟨C,m.1⟩
    have ne : localSupport P i.val ≠ ∅ := mt (empty i).mp m.2.1.ne'
    cases b
    · have out := m.2.2.resolve_left (by decide)
      refine ⟨⟨inr (some ⟨_,Dormant.bud_uncovered c cut P i out⟩),?_⟩,rfl⟩
      intro l eq
      have same : i = l.val := Dormant.bud_injective c H eq
      exact ne (same.symm ▸ l.property.2)
    · refine ⟨⟨inl i,fun p => ne p.2⟩,?_⟩
      exact ite_eq_right ne
  · by_cases yes : ∃ i : ↥(wallKids s Z t j H), lookupTip s Z t j H ∈ i.val
    · obtain ⟨i,mi⟩ := yes
      have zero : localSupport P i.val = ∅ := (empty i).mpr (m i.val i.property mi)
      exact ⟨⟨inl i,fun p => p.1 mi⟩,ite_eq_left zero⟩
    · have direct (i : ↥(wallKids s Z t j H)) : lookupTip s Z t j H ∉ i.val :=
        fun hx => yes ⟨i,hx⟩
      have tip := split_read c cut
      have reg : lookupTip s Z t j H ∈ region s Z t j (s ∆ P) := by
        rw [region,mem_band]
        exact .inr ⟨_,tip.1,.inl rfl⟩
      refine ⟨⟨inr (some ⟨lookupTip s Z t j H,mem_filter.mpr
        ⟨mem_inter.mpr ⟨reg,tip.2.1⟩,direct⟩⟩),?_⟩,rfl⟩
      intro l
      exact tip_ne_bud c cut (kid_data l.val).1
  · exact ⟨⟨inr none,trivial⟩,rfl⟩

theorem fromLocal (v : Valid s Z t j H prev (extract xs))
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) :
    let P := decode s Z t j H (extract xs)
    ∀ y : Dormant.K s Z t j H P, ∃ x : EndSet s Z t j H xs,
      physicalName s Z t j H x.val = localName s Z t j H P y.val := by
  intro P y
  have empty := decoded_empty v c cut valid
  rcases y with ⟨(i|(_|z)),m⟩
  · by_cases idle : localSupport P i.val = ∅
    · have tip := kept_tip m idle
      refine ⟨⟨inr false,?_⟩,(ite_eq_left idle).symm⟩
      intro C mc inC
      have same : (⟨C,mc⟩ : ↥(wallKids s Z t j H)) = i := by
        by_contra ne
        exact disjoint_left.mp (c.src.kid_disjoint _ _ ne) inC tip
      exact (congrArg (fun l : ↥(wallKids s Z t j H) => (extract xs).count l.val)
        same).trans ((empty i).mp idle)
    · exact ⟨⟨inl (inr i.val,true),i.property,Nat.pos_of_ne_zero (mt (empty i).mpr idle),
        Or.inl rfl⟩,(ite_eq_right idle).symm⟩
  · exact ⟨⟨inr true,trivial⟩,rfl⟩
  · have hreg : z.val ∈ region s Z t j (s ∆ P) := (mem_inter.mp (mem_filter.mp z.property).1).1
    have inside : z.val ∈ H := (mem_inter.mp (mem_filter.mp z.property).1).2
    have out : ∀ i : ↥(wallKids s Z t j H), z.val ∉ i.val := (mem_filter.mp z.property).2
    have casesOf (u : Node n r N) (mem : u ∈ region s Z t j (s ∆ P)) :
        (∃ e ∈ P, ∃ b, inl (e,b) = u) ∨
          ∃ q ∈ keptPairs s Z t j, u = q.1 ∨ u = q.2 := by
      rw [region,mem_band,touch_toggle] at mem
      exact mem
    rcases casesOf z.val hreg with ⟨e,me,b,eq⟩|aux
    · have free (i : ↥(wallKids s Z t j H)) : e ∉ localSupport univ i.val := by
        intro he
        obtain ⟨_,b',hb⟩ := mem_filter.mp he
        exact out i (eq ▸ (c.src.real_complete (kid_data i).1 e b).mpr
          ((c.src.real_complete (kid_data i).1 e b').mp hb))
      have direct := directPart_iff.mpr ⟨me,free⟩
      dsimp only [P,decode] at direct
      rw [splice_direct _ (fun i => (v.tip c cut valid i).1)] at direct
      exact ⟨⟨inl (inl e,b),(directPart_iff.mp direct).1⟩,congrArg (inr ∘ some) eq⟩
    · have par := split_read c cut
      rcases (c.reduced_external_buds.direct_iff cut par inside aux).mp
          (fun J ch => out ⟨J,(c.src.wallKids_child cut).mpr ch⟩) with
        ⟨same,_⟩|⟨C,ch,q,sp,ne,eq⟩
      · refine ⟨⟨inr false,?_⟩,congrArg (inr ∘ some) same.symm⟩
        intro C mc hi
        exact (out ⟨C,mc⟩ (same.symm ▸ hi)).elim
      · let i : ↥(wallKids s Z t j H) := ⟨C,(c.src.wallKids_child cut).mpr ch⟩
        have bud : wallBud s Z t j C = z.val := (Records.endpoints c ch.1 sp).2.trans eq.symm
        have ordinary := mt (c.reduced_external_buds.inherited_iff cut ch par sp).1.mpr ne
        have pos : 0 < (extract xs).count C := by
          apply Nat.pos_of_ne_zero
          intro zero
          exact m ⟨i,ordinary,(empty i).mpr zero⟩ bud.symm
        exact ⟨⟨inl (inr C,false),i.property,pos,Or.inr ordinary⟩,congrArg (inr ∘ some) bud⟩

noncomputable def bijection (v : Valid s Z t j H prev (extract xs))
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) :
    EndSet s Z t j H xs ≃ Dormant.K s Z t j H (decode s Z t j H (extract xs)) := by
  let f := fun x => (toLocal v c cut valid x).choose
  have matchf := fun x => (toLocal v c cut valid x).choose_spec
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y eq
    apply physical_inj c cut
    exact (matchf x).symm.trans ((congrArg
      (fun z : Dormant.K s Z t j H (decode s Z t j H (extract xs)) =>
        localName s Z t j H (decode s Z t j H (extract xs)) z.val)
      eq).trans (matchf y))
  · intro y
    obtain ⟨x,hx⟩ := fromLocal v c cut valid y
    exact ⟨x,local_inj c ((matchf x).trans hx)⟩

theorem corresponding (v : Valid s Z t j H prev (extract xs))
    (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (x : EndSet s Z t j H xs) :
    localName s Z t j H _ (bijection v c cut valid x).val = physicalName s Z t j H x.val :=
  (toLocal v c cut valid x).choose_spec

end UMP.HI.PhaseLink.Reduced.Static.Join
