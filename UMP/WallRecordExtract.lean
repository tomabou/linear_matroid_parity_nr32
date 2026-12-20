import UMP.WallRecordPrefix

/-! Decode arbitrary selected prefixes, irrespective of their enumeration.
Only nonzero terminal exits are required. In particular a zero intermediate
exit need not have any associated support. -/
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
variable {prev : Cache n r N F} {p : Pair n r N F} {xs : List (Pair n r N F)}

def indices (xs : List (Pair n r N F)) (C : Wall n r N) : Finset ℕ :=
  ((xs.filter fun p => p.owner = .inr C).map Pair.index).toFinset

def extract (xs : List (Pair n r N F)) : Plan n r N :=
  ⟨(xs.filterMap fun p => p.owner.getLeft?).toFinset,
    fun C => (indices xs C).sup id,fun C i =>
      (xs.find? fun p => p.owner = .inr C ∧ p.index = i).bind Pair.support⟩

def Ends (xs : List (Pair n r N F)) : Prop :=
  ∀ p ∈ xs, (∀ q ∈ xs, q.owner = p.owner → q.index ≤ p.index) → p.exit.value ≠ 0

omit [Field F] in
theorem mem_indices :
    k ∈ indices xs C ↔ ∃ p ∈ xs, p.owner = .inr C ∧ p.index = k := by
  simp only [indices,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq,and_assoc]

omit [Field F] in
theorem extract_atom {e : Fin n} :
    e ∈ (extract xs).atoms ↔ ∃ p ∈ xs, p.owner = .inl e := by
  have eq (p : Pair n r N F) : p.owner.getLeft? = some e ↔ p.owner = .inl e := by
    cases p.owner <;> simp
  simp only [extract,List.mem_toFinset,List.mem_filterMap,eq]

omit [Field F] in
theorem extract_le (m : p ∈ xs) (e : p.owner = .inr C) :
    p.index ≤ (extract xs).count C :=
  Finset.le_sup (f := id) (mem_indices.mpr ⟨p,m,e,rfl⟩)

omit [Field F] in
theorem extract_max (pos : 0 < (extract xs).count C) :
    ∃ p ∈ xs, p.owner = .inr C ∧ p.index = (extract xs).count C := by
  apply mem_indices.mp
  have ne : (indices xs C).Nonempty := by
    by_contra no
    have e := Finset.not_nonempty_iff_eq_empty.mp no
    simp [extract,e] at pos
  obtain ⟨i,m,eq⟩ := Finset.exists_mem_eq_sup _ ne id
  change (indices xs C).sup id ∈ _
  rw [eq]
  exact m

omit [Field F] in
theorem extract_choose (pre : Prefixes xs) (m : p ∈ xs) (e : p.owner = .inr C) :
    (extract xs).choose C p.index = p.support := by
  let ok := fun v : Pair n r N F => decide (v.owner = .inr C ∧ v.index = p.index)
  change (xs.find? ok).bind Pair.support = _
  cases eq : xs.find? ok with
  | none => exact (List.find?_eq_none.mp eq p m (by simp [ok,e])).elim
  | some v =>
    have test : v.owner = .inr C ∧ v.index = p.index := by
      have pass := List.find?_some eq
      simpa only [ok,decide_eq_true_eq] using pass
    have ve := pre.unique (List.mem_of_find?_eq_some eq) m (test.1.trans e.symm) test.2
    subst v
    rfl

theorem extract_cover (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (pre : Prefixes xs)
    (lo : 0 < k) (hi : k ≤ (extract xs).count C) :
    ∃ p ∈ xs, p.owner = .inr C ∧ p.index = k := by
  obtain ⟨p,mem,owner,num⟩ := extract_max (lo.trans_le hi)
  by_cases eq : k = p.index
  · exact ⟨p,mem,owner,eq.symm⟩
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp mem
  obtain ⟨i,own,ix⟩ := Shell.Chain.Prefix.earlier _ _ pre a (k-1)
    (by omega)
  have mem := xs.get_mem i
  have pos := table_pos c mh (onTable _ mem)
  change (xs.get i).index-1 = k-1 at ix
  exact ⟨_,mem,own.trans owner,by omega⟩

theorem extract_valid (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (pre : Prefixes xs) (ends : Ends xs) :
    Valid s Z t j H prev (extract xs) := by
  constructor
  · intro e m
    obtain ⟨p,mp,own⟩ := extract_atom.mp m
    exact (table_atom c mh (onTable _ mp) own).1
  intro C _
  constructor
  · intro k lo hi
    obtain ⟨p,mp,own,rfl⟩ := extract_cover c mh onTable pre lo hi
    rw [extract_choose pre mp own]
    exact (table_child c mh (onTable _ mp) own).2.1
  · intro lo
    obtain ⟨p,mp,own,num⟩ := extract_max lo
    rw [← num,extract_choose pre mp own]
    intro gap
    have live := ends p mp fun _ mq eq => (extract_le mq (eq.trans own)).trans num.ge
    have rep := (table_child c mh (onTable _ mp) own).2.2
    rw [gap] at rep
    exact live (by rw [← rep];rfl)

theorem extract_perm (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (pre : Prefixes xs) :
    (display s Z t j H prev (extract xs)).Perm xs := by
  apply (List.perm_ext_iff_of_nodup (Prefixes.nodup (display_prefix _ _ _ _ _ _ _))
    pre.nodup).mpr
  intro p
  rw [display_mem]
  constructor
  · rintro (⟨e,me,rfl⟩|⟨C,_,i,lo,hi,rfl⟩)
    · obtain ⟨x,m,own⟩ := extract_atom.mp me
      rw [(table_atom c mh (onTable _ m) own).2]
      exact m
    · obtain ⟨x,m,own,rfl⟩ := extract_cover c mh onTable pre lo hi
      rw [extract_choose pre m own,(table_child c mh (onTable _ m) own).2.2]
      exact m
  · intro m
    cases eq : p.owner with
    | inl e =>
      exact .inl ⟨e,extract_atom.mpr ⟨p,m,eq⟩,(table_atom c mh (onTable p m) eq).2⟩
    | inr C =>
      obtain ⟨mc,_,same⟩ := table_child c mh (onTable p m) eq
      exact .inr ⟨C,mc,_,table_pos c mh (onTable p m),extract_le m eq,
        by rw [extract_choose pre m eq];exact same⟩

theorem extract_spec (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (pre : Prefixes xs) (ends : Ends xs) :
    let P := decode s Z t j H (extract xs)
    P ⊆ localSupport univ H ∧ P.card = xs.length ∧ Canonical s Z t j H prev P := by
  have spec := (extract_valid c mh onTable pre ends).decode_spec c mh valid
  exact ⟨spec.1,spec.2.1.trans (extract_perm c mh onTable pre).length_eq,spec.2.2⟩

end Plan
end UMP.HI.PhaseLink.Reduced.Static.Records
