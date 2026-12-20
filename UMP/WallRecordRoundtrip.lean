import UMP.WallRecordExtract

/-! The actual finite table represents exactly the canonical supports.
Equality of the physical probe with the compressed determinant is a
separate assertion. No such equality is assumed in this round trip. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Records
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open scoped symmDiff
variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {k : ℕ} {row : ℕ → Entry n r N F}
    {q : Node n r N × Node n r N}

namespace Plan
variable {d : Plan n r N} {prev : Cache n r N F} {p : Pair n r N F}

theorem display_atom {e : Fin n} :
    e ∈ (extract (display s Z t j H prev d)).atoms ↔ e ∈ d.atoms := by
  rw [extract_atom]
  constructor
  · rintro ⟨p,m,eq⟩
    rcases display_mem.mp m with ⟨f,mf,rfl⟩|⟨_,_,_,_,_,rfl⟩
    · exact (Sum.inl.inj eq : f = e) ▸ mf
    · exact nomatch eq
  · intro m
    exact ⟨_,display_mem.mpr (.inl ⟨_,m,rfl⟩),rfl⟩

theorem display_count (d : Plan n r N) (prev : Cache n r N F)
    (mc : C ∈ wallKids s Z t j H) :
    (extract (display s Z t j H prev d)).count C = d.count C := by
  apply le_antisymm
  · change (indices (display s Z t j H prev d) C).sup id ≤ d.count C
    refine Finset.sup_le ?_
    intro i mi
    obtain ⟨p,m,eq,rfl⟩ := mem_indices.mp mi
    rcases display_mem.mp m with ⟨_,_,rfl⟩|⟨J,_,_,_,hi,rfl⟩
    · exact nomatch eq
    · have same : J = C := Sum.inr.inj eq
      subst J
      exact hi
  · by_cases pos : 0 < d.count C
    · have m : materialize s Z t j H C (prev C) (d.count C,d.choose C (d.count C)) ∈
          display s Z t j H prev d :=
        display_mem.mpr (.inr ⟨_,mc,_,pos,le_rfl,rfl⟩)
      exact extract_le m rfl
    · omega

theorem display_terminal (d : Plan n r N) (prev : Cache n r N F)
    (mc : C ∈ wallKids s Z t j H) :
    (extract (display s Z t j H prev d)).terminal C = d.terminal C := by
  rw [terminal,terminal,display_count d prev mc]
  by_cases eq : d.count C = 0
  · simp [eq]
  have m : materialize s Z t j H C (prev C) (d.count C,d.choose C (d.count C)) ∈
      display s Z t j H prev d :=
    display_mem.mpr (.inr ⟨_,mc,_,Nat.pos_of_ne_zero eq,le_rfl,rfl⟩)
  have same : (extract (display s Z t j H prev d)).choose C (d.count C) = d.choose C (d.count C) :=
    extract_choose (display_prefix _ _ _ _ _ _ _) m rfl
  rw [same]

theorem display_decode (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) (d : Plan n r N) :
    decode s Z t j H (extract (display s Z t j H prev d)) = decode s Z t j H d := by
  have atoms : (extract (display s Z t j H prev d)).atoms = d.atoms :=
    Finset.ext fun _ => display_atom
  have ends : (fun i : ↥(wallKids s Z t j H) =>
      (extract (display s Z t j H prev d)).terminal i.val) =
      fun i => d.terminal i.val := funext fun i => display_terminal d prev i.property
  rw [decode,decode,atoms,ends]

theorem Valid.display_ends (v : Valid s Z t j H prev d) (c : Contacts h t j ps)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j ps H prev) :
    Ends (display s Z t j H prev d) := by
  intro p m big
  rcases display_mem.mp m with ⟨e,_,rfl⟩|⟨C,mc,i,lo,hi,rfl⟩
  · intro zero
    have bad := congrFun zero (tagged s Z (.inl (e,true) : Node n r N))
    simp [direct,atom,axis] at bad
  · have pos := lo.trans_le hi
    have eq : i = d.count C :=
      le_antisymm hi (big _ (display_mem.mpr (.inr ⟨_,mc,_,pos,le_rfl,rfl⟩)) rfl)
    subst i
    have ch := (c.src.wallKids_child mh).mp mc
    exact mt (column_zero c ch.1 (valid C ch) ((v.2 C mc).1 _ pos le_rfl)).mp
      ((v.2 C mc).2 pos)

/-- Every canonical support has a deterministic realization as a prefix of
the actual table, with no dependency on an external successful test. -/
theorem realize (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (sub : P ⊆ localSupport univ H)
    (can : Canonical s Z t j H prev P) :
    let xs := display s Z t j H prev (buildPlan s Z t j H prev P)
    (∀ p ∈ xs, p ∈ table s Z t j H prev) ∧ Prefixes xs ∧ Ends xs ∧
      decode s Z t j H (extract xs) = P ∧ xs.length = P.card := by
  intro xs
  have v := build_valid sub can
  refine ⟨fun _ => v.on_table c mh,display_prefix _ _ _ _ _ _ _,v.display_ends c mh valid,?_,?_⟩
  · rw [display_decode,decode_build]
  · have num := (v.decode_spec c mh valid).2.1
    rw [decode_build] at num
    exact num.symm

theorem canonical_iff (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) :
    P ⊆ localSupport univ H ∧ P.card = k ∧ Canonical s Z t j H prev P ↔
    ∃ xs, (∀ p ∈ xs, p ∈ table s Z t j H prev) ∧ Prefixes xs ∧ Ends xs ∧
      decode s Z t j H (extract xs) = P ∧ xs.length = k := by
  constructor
  · rintro ⟨sub,num,can⟩
    obtain ⟨m,pre,live,eq,len⟩ := realize c mh valid sub can
    exact ⟨_,m,pre,live,eq,len.trans num⟩
  · rintro ⟨xs,m,pre,live,rfl,rfl⟩
    exact extract_spec c mh valid m pre live

theorem realize_test (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (sub : P ⊆ localSupport univ H)
    (pos : 0 < P.card) (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F)
    (pass : Named.LocalTest s Z t j ps H P β) :
    ∃ xs, (∀ p ∈ xs, p ∈ table s Z t j H prev) ∧ Prefixes xs ∧ Ends xs ∧
      xs.length = P.card ∧
      let R := decode s Z t j H (extract xs)
      (R ∩ s).card = (P ∩ s).card ∧ Screen s Z t j ps H prev R β := by
  obtain ⟨R,inside,len,side,can,ok⟩ := canonical_detect c mh valid sub pos β pass
  obtain ⟨xs,m,pre,live,eq,num⟩ := (canonical_iff c mh valid).mp ⟨inside,len,can⟩
  exact ⟨xs,m,pre,live,num,by rw [eq];exact ⟨side,ok⟩⟩

end Plan
end UMP.HI.PhaseLink.Reduced.Static.Records
