import UMP.WallRecordHeight
import UMP.HIWallRebuild
import UMP.HIWallSplice
import UMP.HIWallAnchorTree

/-! Finite parent table. Each endpoint has an independent physical column
and private wiring. The single starting tip is not duplicated in the list.
The first entrance of its inheriting child connects only to that tip. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Records
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open scoped symmDiff
variable {F : Type} [Field F] {n r N : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {k : ℕ} {row : ℕ → Entry n r N F}
    {q : Node n r N × Node n r N}

inductive Wire (n r N : ℕ) where
  | plain
  | anchor
  | joint (child : Wall n r N) (index : ℕ)
  deriving DecidableEq

structure Port (n r N : ℕ) (F : Type) where
  grade : ℕ
  wire : Wire n r N
  value : Node n r N ⊕ Node n r N → F

structure Pair (n r N : ℕ) (F : Type) where
  owner : Fin n ⊕ Wall n r N
  index : ℕ
  support : Option (UMP.Selection n)
  enter : Port n r N F
  exit : Port n r N F

def axis (s : UMP.Selection n) (Z : Finset (Fin r)) (z : Node n r N) :
    Node n r N ⊕ Node n r N → F := Pi.single (tagged s Z z) 1

section Build
variable (s Z t j H C row)

def anchor : Port n r N F :=
  ⟨beginAt s Z t j H,.anchor,axis s Z (lookupTip s Z t j H)⟩

def entrance (k : ℕ) : Port n r N F :=
  let g := 2*t.tick H + 2 - (beginAt s Z t j C + k)
  if k = 1 then
    if lookupTip s Z t j H ∈ C then ⟨g,.anchor,0⟩
    else ⟨g,.plain,axis s Z (wallBud s Z t j C)⟩
  else ⟨g,.joint C (k-1),0⟩

def materialize (item : ℕ × Option (UMP.Selection n)) : Pair n r N F :=
  ⟨.inr C,item.1,item.2,entrance s Z t j H C item.1,
   ⟨beginAt s Z t j C + item.1,.joint C item.1,column row item.1 item.2⟩⟩

def allChildren (prev : Cache n r N F) : List (Pair n r N F) :=
  (scheduleWalls (wallKids s Z t j H)).flatMap fun K =>
    (ladder K (prev K)).map (materialize s Z t j H K (prev K))

def atom (e : Fin n) (b : Bool) : Port n r N F :=
  let z : Node n r N := .inl (e,b)
  ⟨(((setup s Z N).frozen t j).positivePart.level z).toNat,.plain,axis s Z z⟩

def direct (e : Fin n) : Pair n r N F :=
  ⟨.inl e,1,some {e},atom s Z t j e false,atom s Z t j e true⟩

def directIds :=
  directPart (localSupport univ H) (wallKids s Z t j H)

def table (prev : Cache n r N F) : List (Pair n r N F) :=
  ((directIds s Z t j H).sort (· ≤ ·)).map (direct s Z t j) ++ allChildren s Z t j H prev

end Build

variable {a : Option (UMP.Selection n)} {prev : Cache n r N F} {p : Pair n r N F}

omit [Field F] in
theorem scheduled : C ∈ scheduleWalls (wallKids s Z t j H) ↔ C ∈ wallKids s Z t j H := by
  rw [← List.mem_toFinset, (schedule_spec _).1]

theorem mem_children (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j) :
    p ∈ allChildren s Z t j H prev ↔
      ∃ C, Child ((setup s Z N).frozen t j).positivePart H C ∧
        ∃ i a, (i,a) ∈ ladder C (prev C) ∧ materialize s Z t j H C (prev C) (i,a) = p := by
  simp only [allChildren,List.mem_flatMap,List.mem_map,scheduled,c.src.wallKids_child mh,
    Prod.exists]

theorem mem_table (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j) :
    p ∈ table s Z t j H prev ↔
      (∃ e ∈ directIds s Z t j H, direct s Z t j e = p) ∨
      ∃ C, Child ((setup s Z N).frozen t j).positivePart H C ∧
        ∃ i a, (i,a) ∈ ladder C (prev C) ∧ materialize s Z t j H C (prev C) (i,a) = p := by
  simp only [table,List.mem_append,List.mem_map,Finset.mem_sort,mem_children c mh]

theorem table_complete (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (ch : Child ((setup s Z N).frozen t j).positivePart H C)
    (lo : 0 < k) (hi : k ≤ capacity C) (m : P ∈ (prev C k).ids) :
    materialize s Z t j H C (prev C) (k,some P) ∈ table s Z t j H prev :=
  (mem_table c mh).mpr (.inr ⟨C,ch,k,_,ladder_complete lo hi m,rfl⟩)

theorem table_gap (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (ch : Child ((setup s Z N).frozen t j).positivePart H C) :
    materialize s Z t j H C (prev C) (k,none) ∈ table s Z t j H prev ↔
      0 < k ∧ k ≤ last C (prev C) ∧ (prev C k).ids = [] := by
  constructor
  · intro m
    rcases (mem_table c mh).mp m with ⟨_,_,e⟩|⟨J,_,i,b,l,e⟩
    · exact nomatch congrArg Pair.owner e
    · have same : J = C := Sum.inr.inj (congrArg Pair.owner e)
      have it : i = k := congrArg Pair.index e
      have item : b = none := congrArg Pair.support e
      subst J i b
      exact (mem_ladder.trans (and_congr_right fun _ => and_congr_right fun _ => gap)).mp l
  · rintro ⟨lo,hi,empty⟩
    exact (mem_table c mh).mpr (.inr
      ⟨C,ch,k,_,mem_ladder.mpr ⟨lo,hi,gap.mpr empty⟩,rfl⟩)

theorem table_nodup (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) : (table s Z t j H prev).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.Nodup.map (fun _ _ e => Sum.inl.inj (congrArg Pair.owner e))
    (Finset.sort_nodup _ _),List.nodup_flatMap.mpr ⟨?_,?_⟩,?_⟩
  · intro C mc
    have ch := (c.src.wallKids_child mh).mp (scheduled.mp mc)
    exact (ladder_nodup (valid C ch)).map fun _ _ e =>
      Prod.ext (congrArg Pair.index e) (congrArg Pair.support e)
  · apply (schedule_spec _).2.1.pairwise_of_forall_ne
    intro C _ J _ ne x hx hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,eq⟩ := List.mem_map.mp hy
    exact ne (Sum.inr.inj (congrArg Pair.owner eq)).symm
  · intro x hx y hy eqxy
    subst y
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,_,_,_,eq⟩ := (mem_children c mh).mp hy
    exact nomatch congrArg Pair.owner eq

theorem entrance_grade : (entrance s Z t j H C k).grade =
    2*t.tick H + 2 - (beginAt s Z t j C + k) := by
  unfold entrance
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem inherited (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (ch : Child ((setup s Z N).frozen t j).positivePart H C)
    (inC : lookupTip s Z t j H ∈ C) :
    (entrance s Z t j H C 1).wire = .anchor ∧ (entrance s Z t j H C 1).value = 0 ∧
    beginAt s Z t j C = beginAt s Z t j H ∧
    (∀ J, Child ((setup s Z N).frozen t j).positivePart H J →
      lookupTip s Z t j H ∈ J → J = C) ∧
    ∃ u : Fˣ, wallColumn s Z t j ps C ∅ = (u : F) • wallColumn s Z t j ps H ∅ := by
  obtain ⟨sp,unique,ray⟩ := inherited_anchor c mh (split_read c mh) ch inC
  have same : lookupTip s Z t j C = lookupTip s Z t j H := (endpoints c ch.1 sp).1
  exact ⟨by simp [entrance,inC],by simp [entrance,inC],by rw [beginAt,beginAt,same],unique,ray⟩

theorem ordinary (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (ch : Child ((setup s Z N).frozen t j).positivePart H C)
    (out : lookupTip s Z t j H ∉ C) :
    let D := ((setup s Z N).frozen t j).positivePart
    let z := wallBud s Z t j C
    (entrance s Z t j H C 1).wire = .plain ∧
    (entrance s Z t j H C 1).value = axis s Z z ∧
    z ∈ H ∧ (∀ J, Child D H J → z ∉ J) ∧
    D.level (lookupTip s Z t j C) + D.level z = D.nodeTime H := by
  have par := split_read c mh
  have sp := split_read c ch.1
  have ne := mt (c.reduced_external_buds.inherited_iff mh ch par sp).1.mp out
  obtain ⟨inside,direct,time,_⟩ := ordinary_anchor c mh par ch sp ne
  exact ⟨by simp [entrance,out],by simp [entrance,out],inside,direct,time⟩

end UMP.HI.PhaseLink.Reduced.Static.Records
