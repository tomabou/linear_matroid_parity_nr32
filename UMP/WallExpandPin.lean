import UMP.WallExpandSeat

/-! # Resolving the inherited tip from real child records

Only one selected head can inherit the starting slot. Characterize
exactly which of the joint-free positions disappear in that case. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Records.Plan.Seat
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Shell.Chain
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {t : State (Node n r N) F} {H C : Wall n r N} {xs : List (Pair n r N F)}
    {A : PairMatrix F r n} {ps : List (Frozen.Pivot (Node n r N))}
    {h : Completed A s Z} {prev : Cache n r N F}

theorem selected_child (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) {i : Fin xs.length}
    (eq : owner xs i = .inr C) :
    C ∈ wallKids s Z t j H ∧ 0 < (extract xs).count C := by
  have m := xs.get_mem i
  exact ⟨(table_child c mh (onTable _ m) eq).1,
    (table_pos c mh (onTable _ m)).trans_le (extract_le m eq)⟩

theorem pin_info (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) {x : Index xs}
    (px : pin s Z t j H xs (addr x) = true) :
    ∃ C ∈ wallKids s Z t j H, lookupTip s Z t j H ∈ C ∧
      0 < (extract xs).count C ∧ key x = .inl (.inr C,false) := by
  rcases x with ⟨i|l|b,hx⟩
  · change pin s Z t j H xs (.inl (owner xs i)) = true at px
    cases eq : owner xs i with
    | inl e => simp [eq,pin] at px
    | inr C =>
      rw [eq] at px
      obtain ⟨mc,pos⟩ := selected_child c mh onTable eq
      refine ⟨C,mc,of_decide_eq_true px,pos,?_⟩
      change Sum.inl (owner xs i,false) = _
      rw [eq]
  · contradiction
  · contradiction

theorem pin_unique (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (pre : Prefixes xs)
    {x y : Index xs} (px : pin s Z t j H xs (addr x) = true)
    (py : pin s Z t j H xs (addr y) = true) : x = y := by
  obtain ⟨C,mc,z,_,eq⟩ := pin_info c mh onTable px
  obtain ⟨D,md,w,_,same⟩ := pin_info c mh onTable py
  have eqCD : C = D := by
    by_contra ne
    have disj := c.src.kid_disjoint (H := H) ⟨C,mc⟩ ⟨D,md⟩
      (fun e => ne (congrArg Subtype.val e))
    exact Finset.disjoint_left.mp disj z w
  subst D
  exact key_injective pre (eq.trans same.symm)

theorem start_iff (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (pre : Prefixes xs) :
    survive s Z t j H xs (.inr false) ↔
      ¬∃ y : Index xs, pin s Z t j H xs (addr y) = true := by
  constructor
  · rintro survives ⟨y,py⟩
    obtain ⟨C,mc,z,pos,_⟩ := pin_info c mh onTable py
    exact pos.ne' (survives C mc z)
  · intro clear C _ z
    by_contra nonempty
    obtain ⟨p,mp,eq,_⟩ := extract_max (Nat.pos_of_ne_zero nonempty)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mp
    obtain ⟨y,hy⟩ := covers_owner pre i false
    apply clear
    refine ⟨y,?_⟩
    have same : owner xs i = .inr C := eq
    rw [same] at hy
    rcases y with ⟨a|l|b,hy'⟩
    · have own : owner xs a = .inr C := congrArg Prod.fst (Sum.inl.inj hy)
      change pin s Z t j H xs (.inl (owner xs a)) = true
      rw [own]
      exact decide_eq_true z
    · exact nomatch congrArg Prod.snd (Sum.inl.inj hy)
    · exact nomatch hy

theorem survive_iff (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (pre : Prefixes xs)
    (x : Index xs) :
    survive s Z t j H xs (key x) ↔
      pin s Z t j H xs (addr x) = false ∧
      ((∃ y : Index xs, pin s Z t j H xs (addr y) = true) → x ≠ start xs) := by
  rcases x with ⟨i|i|b,m⟩
  · have ne : (⟨.inl i,m⟩ : Index xs) ≠ start xs := fun e => nomatch congrArg Subtype.val e
    rw [and_iff_left (fun _ => ne)]
    change survive s Z t j H xs (.inl (owner xs i,false)) ↔
      pin s Z t j H xs (.inl (owner xs i)) = false
    cases eq : owner xs i with
    | inl e => exact ⟨fun _ => rfl,fun _ => extract_atom.mpr ⟨_,xs.get_mem i,eq⟩⟩
    | inr C =>
      obtain ⟨mc,pos⟩ := selected_child c mh onTable eq
      simp [survive,mc,pos,pin]
  · have ne : (⟨.inr (.inl i),m⟩ : Index xs) ≠ start xs :=
      fun e => nomatch congrArg Subtype.val e
    refine iff_of_true ?_ ⟨rfl,fun _ => ne⟩
    change survive s Z t j H xs (.inl (owner xs i,true))
    cases eq : owner xs i with
    | inl e => exact extract_atom.mpr ⟨_,xs.get_mem i,eq⟩
    | inr C =>
      obtain ⟨mc,pos⟩ := selected_child c mh onTable eq
      exact ⟨mc,pos,.inl rfl⟩
  · cases b
    · change survive s Z t j H xs (.inr false) ↔ false = false ∧
        ((∃ y : Index xs, pin s Z t j H xs (addr y) = true) → start xs ≠ start xs)
      simp only [true_and,ne_eq,not_true_eq_false,imp_false]
      exact start_iff c mh onTable pre
    · refine iff_of_true True.intro ⟨rfl,fun _ e => ?_⟩
      exact nomatch congrArg Subtype.val e

end UMP.HI.PhaseLink.Reduced.Static.Records.Plan.Seat
