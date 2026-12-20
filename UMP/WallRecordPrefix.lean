import UMP.WallRecordPlan

/-! Encoding makes one prefix of actual choices in the sense used by
the forced-edge determinant theorem. The owner is either a direct pair
or a child wall. Chain steps are zero-based, record indices one-based. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Records
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open scoped symmDiff
variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {k : ℕ} {row : ℕ → Entry n r N F}
    {q : Node n r N × Node n r N}

open Shell.Chain
namespace Plan
variable {d : Plan n r N} {prev : Cache n r N F} {p : Pair n r N F}
    {xs : List (Pair n r N F)}

def keyOf (p : Pair n r N F) := (p.owner,p.index - 1)

def Prefixes (xs : List (Pair n r N F)) :=
  Prefix (fun i => (xs.get i).owner) (fun i => (xs.get i).index - 1)

theorem display_keys (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) (d : Plan n r N) :
    ((display s Z t j H prev d).map keyOf).Nodup := by
  rw [display,List.map_append,List.map_map,List.map_flatMap,List.nodup_append]
  simp only [List.map_map]
  refine ⟨List.Nodup.map (fun _ _ e => Sum.inl.inj (congrArg Prod.fst e))
    (Finset.sort_nodup _ _),List.nodup_flatMap.mpr ⟨?_,?_⟩,?_⟩
  · intro C _
    apply (List.nodup_range' 1).map_on
    intro i hi k hk eq
    have same : i-1 = k-1 := congrArg Prod.snd eq
    obtain ⟨_,_,e⟩ := List.mem_range'.mp hi
    obtain ⟨_,_,f⟩ := List.mem_range'.mp hk
    omega
  · apply (schedule_spec _).2.1.pairwise_of_forall_ne
    intro C _ J _ ne x hx hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,eq⟩ := List.mem_map.mp hy
    exact ne (Sum.inr.inj (congrArg Prod.fst eq)).symm
  · intro x hx y hy eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,m⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact nomatch congrArg Prod.fst eq

theorem display_prefix (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) (d : Plan n r N) :
    Prefixes (display s Z t j H prev d) := by
  let l := display s Z t j H prev d
  have key := display_keys s Z t j H prev d
  constructor
  · intro i u eq
    have nodup := List.nodup_iff_injective_get.mp key
    have same : (l.map keyOf).get ⟨i.val,by rw [List.length_map];exact i.isLt⟩ =
        (l.map keyOf).get ⟨u.val,by rw [List.length_map];exact u.isLt⟩ := by
      simp only [List.get_eq_getElem,List.getElem_map]
      exact eq
    exact Fin.ext (congrArg (fun x : Fin (l.map keyOf).length => x.val) (nodup same))
  · intro i nz
    change (l.get i).index - 1 ≠ 0 at nz
    rcases display_mem.mp (l.get_mem i) with ⟨_,_,eq⟩|⟨C,mc,k,lo,hi,eq⟩
    · exact (nz (by rw [← eq];rfl)).elim
    have gt : 1 < k := by
      have a : k - 1 ≠ 0 := by rw [← eq] at nz;exact nz
      omega
    have m : materialize s Z t j H C (prev C) (k-1,d.choose C (k-1)) ∈ l :=
      display_mem.mpr (.inr ⟨C,mc,_,by omega,by omega,rfl⟩)
    obtain ⟨z,ez⟩ := List.mem_iff_get.mp m
    refine ⟨z,?_⟩
    change (l.get z).owner = (l.get i).owner ∧
      (l.get z).index - 1 + 1 = (l.get i).index - 1
    rw [ez,← eq]
    exact ⟨rfl,Nat.sub_add_cancel (by omega : 1 ≤ k-1)⟩

omit [Field F] in
theorem Prefixes.unique (h : Prefixes xs) {p q : Pair n r N F} (mp : p ∈ xs)
    (mq : q ∈ xs) (a : p.owner = q.owner) (b : p.index = q.index) : p = q := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mp
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp mq
  exact congrArg xs.get (h.1 (Prod.ext a (congrArg (· - 1) b)))

omit [Field F] in
theorem Prefixes.nodup (h : Prefixes xs) : xs.Nodup :=
  List.nodup_iff_injective_get.mpr fun _ _ e => h.1 (congrArg keyOf e)

theorem table_child (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (m : p ∈ table s Z t j H prev) (e : p.owner = .inr C) :
    C ∈ wallKids s Z t j H ∧ (p.index,p.support) ∈ ladder C (prev C) ∧
    materialize s Z t j H C (prev C) (p.index,p.support) = p := by
  rcases (mem_table c mh).mp m with ⟨_,_,rfl⟩|⟨K,ch,_,_,mem,rfl⟩
  · exact nomatch e
  have eq : K = C := Sum.inr.inj e
  subst C
  exact ⟨(c.src.wallKids_child mh).mpr ch,mem,rfl⟩

theorem table_atom (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (m : p ∈ table s Z t j H prev) {e : Fin n} (eq : p.owner = .inl e) :
    e ∈ directIds s Z t j H ∧ direct s Z t j e = p := by
  rcases (mem_table c mh).mp m with ⟨f,mf,rfl⟩|⟨_,_,_,_,_,rfl⟩
  · have ef : f = e := Sum.inl.inj eq
    subst f
    exact ⟨mf,rfl⟩
  · exact nomatch eq

theorem table_pos (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (m : p ∈ table s Z t j H prev) : 0 < p.index := by
  rcases (mem_table c mh).mp m with ⟨_,_,rfl⟩|⟨_,_,_,_,mem,rfl⟩
  · exact Nat.zero_lt_one
  · exact (mem_ladder.mp mem).1

end Plan
end UMP.HI.PhaseLink.Reduced.Static.Records
