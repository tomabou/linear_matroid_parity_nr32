import UMP.WallVisibleNames

namespace UMP.HI.PhaseLink.Reduced.Static.Visible
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Face.Stair Face.Stair.Layout Shell.HubCut Shell.TreeBasis
open Records
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {j : ℕ} {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {prev : Cache n r N F} {k : ℕ}

/-!
A linear-size list of vertex names, numbered in the order of the supplied
bucket. Shared entrances keep only the first option in their cached row.
An empty row has exactly one placeholder. No equality of field vectors
is used for this projection. -/

variable {x : End n r N F} {ends : List (End n r N F)}

def leading (prev : Cache n r N F) (x : End n r N F) : Bool :=
  match x.1.owner with
  | .inl _ => true
  | .inr K => x.2 || decide (x.1.support = (prev K x.1.index).ids.head?)

def origin (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) : PortID n r N → Option (End n r N F)
  | .atom i b => some (direct s Z t j i,b)
  | .enter K l =>
      some (Records.materialize s Z t j H K (prev K) (l,(prev K l).ids.head?),false)
  | .exit K l a => some (Records.materialize s Z t j H K (prev K) (l,a),true)
  | .helper => none

theorem origin_label (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (m : x.1 ∈ table s Z t j H prev) (keep : leading prev x = true) :
    origin s Z t j H prev (label x) = some x := by
  obtain ⟨p,b⟩ := x
  change p ∈ table s Z t j H prev at m
  rcases (mem_table c cut).mp m with ⟨i,_,rfl⟩|⟨K,_,l,r,_,rfl⟩
  · rfl
  cases b
  · have eq : r = (prev K l).ids.head? := by
      exact of_decide_eq_true keep
    subst r
    rfl
  · rfl

omit [Field F] in
theorem head_option (prev : Cache n r N F) (C : Wall n r N) (l : ℕ) :
    (prev C l).ids.head? ∈ options (prev C) l := by
  unfold options
  cases hrow : (prev C l).ids <;> simp

/-- The projection fixes grades as well as numerical components and
private-wire labels. The representative may change the opposite port. -/
theorem leading_copy (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (m : x.1 ∈ table s Z t j H prev) :
    ∃ y : End n r N F, y.1 ∈ table s Z t j H prev ∧ leading prev y = true ∧
      label y = label x ∧ side y = side x := by
  obtain ⟨p,b⟩ := x
  change p ∈ table s Z t j H prev at m
  rcases (mem_table c cut).mp m with ⟨i,mi,rfl⟩|⟨K,ch,l,r,ml,rfl⟩
  · exact ⟨(direct s Z t j i,b),(mem_table c cut).mpr (.inl ⟨i,mi,rfl⟩),rfl,rfl,rfl⟩
  cases b
  · obtain ⟨lo,hi,_⟩ := mem_ladder.mp ml
    have member := mem_ladder.mpr ⟨lo,hi,head_option prev K l⟩
    refine ⟨(Records.materialize s Z t j H K (prev K) (l,(prev K l).ids.head?),false),
      (mem_table c cut).mpr (.inr ⟨K,ch,l,_,member,rfl⟩),?_,rfl,rfl⟩
    simp [leading,Records.materialize]
  · exact ⟨(Records.materialize s Z t j H K (prev K) (l,r),true),
      (mem_table c cut).mpr (.inr ⟨K,ch,l,r,ml,rfl⟩),rfl,rfl,rfl⟩

section
variable (prev ends)

def names : List (PortID n r N) := .helper :: (ends.filter (leading prev)).map label

def size := (names prev ends).length

abbrev Vertex := Fin (size prev ends)

def helper : Vertex prev ends := ⟨0,by simp [size,names]⟩

/-- Capture one array for all vertex reads. -/
def key : Vertex prev ends → PortID n r N :=
  let a := (names prev ends).toArray
  fun i => a[i.val]'(by simp only [a,List.size_toArray]; exact i.isLt)

omit [Field F] in
theorem key_get (i : Vertex prev ends) : key prev ends i = (names prev ends).get i := by
  simp only [key,List.getElem_toArray]
  rfl

omit [Field F] in
theorem key_helper : key prev ends (helper prev ends) = .helper := by
  rw [key_get]
  rfl

omit [Field F] in
theorem size_le : size prev ends ≤ ends.length + 1 := by
  rw [size,names,List.length_cons,List.length_map]
  exact Nat.add_le_add_right (List.length_filter_le _ _) _

end

omit [Field F] in
theorem label_ne_helper (x : End n r N F) : label x ≠ .helper := by
  rcases x with ⟨p,(_|_)⟩ <;> cases h : p.owner <;> simp [label,h]

theorem key_injective (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (nd : ends.Nodup) (mem : ∀ x ∈ ends, x.1 ∈ table s Z t j H prev) :
    Function.Injective (key prev ends) := by
  have unique : (names prev ends).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,(nd.filter _).map_on ?_⟩
    · intro eq
      obtain ⟨x,_,e⟩ := List.mem_map.mp eq
      exact label_ne_helper x e
    · intro x mx y my eq
      obtain ⟨hx,kx⟩ := List.mem_filter.mp mx
      obtain ⟨hy,ky⟩ := List.mem_filter.mp my
      apply Option.some.inj
      rw [← origin_label c cut (mem _ hx) kx,← origin_label c cut (mem _ hy) ky,eq]
  intro i j e
  rw [key_get,key_get] at e
  exact List.nodup_iff_injective_get.mp unique e

theorem key_cases (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (mem : ∀ x ∈ ends, x.1 ∈ table s Z t j H prev) (i : Vertex prev ends) :
    Present s Z t j H prev (key prev ends i) ∧
    (key prev ends i = .helper ∨ ∃ x ∈ ends, leading prev x = true ∧
      label x = key prev ends i ∧ origin s Z t j H prev (key prev ends i) = some x) := by
  have inList : key prev ends i ∈ names prev ends := by
    rw [key_get]
    exact List.get_mem _ _
  rcases List.mem_cons.mp inList with eq|m
  · rw [eq]
    exact ⟨trivial,.inl rfl⟩
  obtain ⟨x,mx,eq⟩ := List.mem_map.mp m
  obtain ⟨hx,kx⟩ := List.mem_filter.mp mx
  rw [← eq]
  exact ⟨(label_spec c cut (mem _ hx)).1,.inr ⟨x,hx,kx,rfl,origin_label c cut (mem _ hx) kx⟩⟩

theorem covered (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (m : x.1 ∈ table s Z t j H prev)
    (closed : ∀ y : End n r N F, y.1 ∈ table s Z t j H prev →
      (side y).grade = (side x).grade → y ∈ ends) :
    ∃ i : Vertex prev ends, key prev ends i = label x := by
  obtain ⟨y,my,ky,eq,a⟩ := leading_copy c cut m
  have mem : label x ∈ names prev ends :=
    .tail _ (List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨closed y my (congrArg Port.grade a),ky⟩,eq⟩)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
  exact ⟨i,(key_get _ _ i).trans hi⟩

end UMP.HI.PhaseLink.Reduced.Static.Visible
