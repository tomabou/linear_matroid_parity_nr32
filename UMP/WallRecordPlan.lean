import UMP.WallRecordStages
import UMP.HIWallCanonical

/-! Assemble actual unit-step prefixes, retaining only the terminal
support at decoding time. The forward construction chooses the first
available cached support on intermediate steps and fills every gap.
No search through sets of child supports occurs in either function. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Records
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open scoped symmDiff
variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {k : ℕ} {row : ℕ → Entry n r N F}
    {q : Node n r N × Node n r N}

structure Plan (n r N : ℕ) where
  atoms : UMP.Selection n
  count : Wall n r N → ℕ
  choose : Wall n r N → ℕ → Option (UMP.Selection n)

namespace Plan
variable {d : Plan n r N} {prev : Cache n r N F} {p : Pair n r N F}

def Valid (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) (d : Plan n r N) : Prop :=
  d.atoms ⊆ directIds s Z t j H ∧
  ∀ C ∈ wallKids s Z t j H,
    (∀ i, 0 < i → i ≤ d.count C → (i,d.choose C i) ∈ ladder C (prev C)) ∧
    (0 < d.count C → d.choose C (d.count C) ≠ none)

def buildPlan (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) (P : UMP.Selection n) : Plan n r N :=
  ⟨directPart P (wallKids s Z t j H),fun C => (localSupport P C).card,fun C i =>
    if i = (localSupport P C).card then some (localSupport P C) else (prev C i).ids.head?⟩

def terminal (d : Plan n r N) (C : Wall n r N) : UMP.Selection n :=
  if d.count C = 0 then ∅ else (d.choose C (d.count C)).getD ∅

def decode (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (d : Plan n r N) :=
  splice (H := H) (s := s) (Z := Z) (t := t) (j := j) d.atoms fun i => d.terminal i.val

def display (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) (d : Plan n r N) :=
  (d.atoms.sort (· ≤ ·)).map (direct s Z t j) ++
    (scheduleWalls (wallKids s Z t j H)).flatMap fun C =>
      (List.range' 1 (d.count C)).map fun i =>
        materialize s Z t j H C (prev C) (i,d.choose C i)

omit [Field F] in
theorem first_mem (row : ℕ → Entry n r N F) (i : ℕ) :
    (row i).ids.head? ∈ options row i := by
  unfold options
  cases (row i).ids <;> simp

omit [Field F] in
theorem build_valid (sub : P ⊆ localSupport univ H) (can : Canonical s Z t j H prev P) :
    Valid s Z t j H prev (buildPlan s Z t j H prev P) := by
  constructor
  · intro e me
    obtain ⟨a,b⟩ := directPart_iff.mp me
    exact directPart_iff.mpr ⟨sub a,b⟩
  intro C mc
  let R := localSupport P C
  have cap : R.card ≤ capacity C := card_le_card (filter_subset_filter _ (subset_univ _))
  dsimp only [buildPlan]
  constructor
  · intro i lo hi
    have m : R ∈ (prev C R.card).ids := by
      have l : R ∈ atLength (prev C) R.card := can ⟨C,mc⟩
      rw [atLength,ite_eq_right (lo.trans_le hi).ne'] at l
      exact l
    split
    · subst i
      exact ladder_complete (lo.trans_le le_rfl) cap m
    · have top := (mem_ladder.mp (ladder_complete (lo.trans_le hi) cap m)).2.1
      exact mem_ladder.mpr ⟨lo,hi.trans top,first_mem _ _⟩
  · simp

omit [Field F] in
theorem terminal_build (prev : Cache n r N F) (P : UMP.Selection n) (C : Wall n r N) :
    (buildPlan s Z t j H prev P).terminal C = localSupport P C := by
  dsimp only [terminal,buildPlan]
  split
  · exact (card_eq_zero.mp (by assumption)).symm
  · simp

omit [Field F] in
theorem decode_build (prev : Cache n r N F) (P : UMP.Selection n) :
    decode s Z t j H (buildPlan s Z t j H prev P) = P := by
  have same : directPart (directPart P (wallKids s Z t j H)) (wallKids s Z t j H) =
      directPart P (wallKids s Z t j H) := by
    ext x
    rw [directPart_iff,directPart_iff]
    tauto
  simp only [decode,splice,terminal_build]
  dsimp only [buildPlan]
  rw [same,splice_self]

theorem display_mem :
    p ∈ display s Z t j H prev d ↔
    (∃ e ∈ d.atoms, direct s Z t j e = p) ∨
    ∃ C ∈ wallKids s Z t j H, ∃ i, 0 < i ∧ i ≤ d.count C ∧
      materialize s Z t j H C (prev C) (i,d.choose C i) = p := by
  have step (i n : ℕ) : i ∈ List.range' 1 n ↔ 0 < i ∧ i ≤ n := by
    rw [List.mem_range']
    constructor
    · rintro ⟨a,lt,eq⟩
      omega
    · rintro ⟨lo,hi⟩
      exact ⟨i-1,by omega,by omega⟩
  simp only [display,List.mem_append,List.mem_map,Finset.mem_sort,List.mem_flatMap,
    scheduled,step,and_assoc]

theorem Valid.on_table (v : Valid s Z t j H prev d) (c : Contacts h t j ps)
    (mh : H ∈ cuts s Z t j) (m : p ∈ display s Z t j H prev d) :
    p ∈ table s Z t j H prev := by
  apply (mem_table c mh).mpr
  rcases display_mem.mp m with ⟨e,me,eq⟩|⟨C,mc,i,lo,hi,eq⟩
  · exact .inl ⟨e,v.1 me,eq⟩
  exact .inr ⟨C,(c.src.wallKids_child mh).mp mc,i,_,(v.2 C mc).1 i lo hi,eq⟩

theorem Valid.tip (v : Valid s Z t j H prev d) (c : Contacts h t j ps)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j ps H prev)
    (i : ↥(wallKids s Z t j H)) :
    d.terminal i.val ⊆ localSupport univ i.val ∧
    (d.terminal i.val).card = d.count i.val ∧
    d.terminal i.val ∈ atLength (prev i.val) (d.count i.val) := by
  unfold terminal
  split
  · rename_i eq
    simp [eq,atLength]
  · rename_i ne
    have pos := Nat.pos_of_ne_zero ne
    obtain ⟨all,live⟩ := v.2 i.val i.property
    have mem := all _ pos le_rfl
    cases eq : d.choose i.val (d.count i.val) with
    | none => exact (live pos eq).elim
    | some R =>
      rw [eq] at mem
      obtain ⟨_,hi,op⟩ := mem_ladder.mp mem
      have ok := valid _ ((c.src.wallKids_child mh).mp i.property)
        _ pos (hi.trans (last_le _ _))
      have mr := mem_options.mp op
      obtain ⟨sub,num⟩ := ok.actual R mr
      exact ⟨sub,num,by rw [atLength,ite_eq_right ne];exact mr⟩

theorem display_length (prev : Cache n r N F) (d : Plan n r N) :
    (display s Z t j H prev d).length =
      d.atoms.card + ∑ i : ↥(wallKids s Z t j H), d.count i.val := by
  simp only [display,List.length_append,List.length_map,Finset.length_sort,
    List.length_flatMap,List.length_range']
  rw [← List.sum_toFinset _ (schedule_spec _).2.1,(schedule_spec _).1]
  exact congrArg (d.atoms.card + ·) (Finset.sum_subtype _ (fun _ => Iff.rfl) _)

theorem Valid.decode_spec (v : Valid s Z t j H prev d) (c : Contacts h t j ps)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j ps H prev) :
    let P := decode s Z t j H d
    P ⊆ localSupport univ H ∧ P.card = (display s Z t j H prev d).length ∧
      Canonical s Z t j H prev P := by
  intro P
  have tips := v.tip c mh valid
  have inside (i : ↥(wallKids s Z t j H)) := (tips i).1
  refine ⟨splice_sub (fun _ m => (directPart_iff.mp (v.1 m)).1) inside,?_,?_⟩
  · have eq : directPart d.atoms (wallKids s Z t j H) = d.atoms := by
      ext e
      rw [directPart_iff]
      exact ⟨And.left,fun m => ⟨m,(directPart_iff.mp (v.1 m)).2⟩⟩
    have num := c.src.splice_count d.atoms inside univ
    simp only [inter_univ,eq] at num
    rw [display_length]
    exact num.trans (congrArg (d.atoms.card + ·) (sum_congr rfl fun i _ => (tips i).2.1))
  · intro i
    dsimp only [P,decode]
    rw [c.src.splice_local _ inside,(tips i).2.1]
    exact (tips i).2.2

end Plan
end UMP.HI.PhaseLink.Reduced.Static.Records
