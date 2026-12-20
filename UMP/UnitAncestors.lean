import UMP.UnitAtlasOrder
import UMP.WallRecordTable

/-!
# Ancestors and children without comparing sets

Take one owner per page, discarding owners born on an earlier page.
The resulting list is ordered by strict inclusion. In particular the
parent can be read in one pass through the pages using any member.
-/
namespace UMP.UnitSearch.Atlas
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H K : Wall n r N}

section
variable {V : Type} {b : Atlas V} {u : Slot V} {z : V} {i : ℕ}

def candidate (b : Atlas V) (z : V) (i : ℕ) : Option (Slot V) := do
  let d ← (b.row i).owner z
  if b.fresh i d then some (i,d) else none

def chain (b : Atlas V) (z : V) := (List.range b.rows.size).filterMap (b.candidate z)

def later (b : Atlas V) (u : Slot V) (z : V) :=
  (b.chain z).filter fun d => decide (u.1 < d.1)

def parent (b : Atlas V) (u : Slot V) :=
  (b.members u).head?.bind fun z => (b.later u z).head?

theorem chosen : b.candidate z i = some u ↔
    i = u.1 ∧ (b.row i).owner z = some u.2 ∧ (b.row i).time u.2 = i := by
  rcases u with ⟨k,d⟩
  cases e : (b.row i).owner z with
  | none => simp [candidate,e]
  | some w =>
    by_cases eq : w = d
    · subst d; simp [candidate,e,fresh,and_comm]
    · simp [candidate,e,eq]

theorem chain_order (b : Atlas V) (z : V) : (b.chain z).Pairwise (fun p q => p.1 < q.1) := by
  refine ((List.sortedLT_range _).pairwise.filterMap _ ?_)
  intro i j lt p hp q hq
  rw [← (chosen.mp hp).1,← (chosen.mp hq).1]
  exact lt

end

namespace Valid
variable (v : Sound a t j)
include v

theorem contained : p ∈ a.chain x ↔ p ∈ a.ring ∧ x ∈ a.set p := by
  simp only [chain,List.mem_filterMap,List.mem_range,chosen]
  constructor
  · rintro ⟨i,lt,rfl,u,e⟩
    obtain ⟨m,h⟩ := ((v.row _ lt).owner p.2 x).mp u
    exact ⟨emitted.mpr ⟨lt,m,e⟩,h⟩
  · rintro ⟨m,h⟩
    exact ⟨p.1,(emitted.mp m).1,rfl,(v.owner m x).mpr h,(emitted.mp m).2.2⟩

theorem witness (m : p ∈ a.ring) : ∃ x ∈ a.set p, a.parent p = (a.later p x).head? := by
  obtain ⟨x,h⟩ := v.inhabited m
  have u : x ∈ a.members p := List.mem_toFinset.mp h
  cases e : a.members p with
  | nil => simp [e] at u
  | cons y l => exact ⟨y,List.mem_toFinset.mpr (show y ∈ a.members p by simp [e]),by simp [parent,e]⟩

variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}

omit v in
theorem monotone (c : Contacts h t j ps) (m : H ∈ cuts s Z t j) (d : K ∈ cuts s Z t j)
    (u : x ∈ H) (w : x ∈ K) : H ⊆ K ↔ t.tick H ≤ t.tick K := by
  constructor
  · intro sub
    by_cases e : H = K
    · rw [e]
    exact (cut_tick_strict m d (Finset.ssubset_iff_subset_ne.mpr ⟨sub,e⟩)).le
  · intro le
    by_contra no
    have sub := (c.src.lam _ m _ d _ u w).resolve_left no
    exact (not_lt.mpr le) (cut_tick_strict d m ⟨sub,no⟩)

theorem up (c : Contacts h t j ps) (m : p ∈ a.ring) (u : x ∈ a.set p) :
    q ∈ a.later p x ↔ q ∈ a.ring ∧ a.set p ⊂ a.set q := by
  rw [later,List.mem_filter,v.contained,decide_eq_true_eq]
  have mp := v.here s Z m
  constructor
  · rintro ⟨⟨d,w⟩,lt⟩
    rw [← v.stamp m,← v.stamp d] at lt
    have mq := v.here s Z d
    exact ⟨d,(monotone c mp mq u w).mpr lt.le,
      fun back => (not_le.mpr lt) ((monotone c mq mp w u).mp back)⟩
  · rintro ⟨d,sub⟩
    exact ⟨⟨d,sub.1 u⟩,by rw [← v.stamp m,← v.stamp d]; exact cut_tick_strict mp (v.here s Z d) sub⟩

theorem upward (c : Contacts h t j ps) (m : p ∈ a.ring) (e : a.parent p = some q) :
    q ∈ a.ring ∧ a.set p ∈ wallKids s Z t j (a.set q) := by
  obtain ⟨x,u,w⟩ := v.witness m
  obtain ⟨l,eq⟩ := List.head?_eq_some_iff.mp (w.symm.trans e)
  obtain ⟨d,sub⟩ := (v.up c m u).mp (show q ∈ a.later p x by simp [eq])
  refine ⟨d,(c.src.wallKids_child (v.here s Z d)).mpr ⟨v.here s Z m,sub,?_⟩⟩
  intro K k below
  obtain ⟨z,mem,rfl⟩ := v.covers (show K ∈ cuts s Z t j from k)
  have haveZ := (v.up c m u).mpr ⟨mem,below⟩
  rw [eq] at haveZ
  rcases List.mem_cons.mp haveZ with e|e
  · subst z; exact Subset.rfl
  have pw : (a.later p x).Pairwise (fun x y => x.1 < y.1) := (chain_order a x).filter _
  rw [eq,List.pairwise_cons] at pw
  rw [monotone c (v.here s Z d) (v.here s Z mem) (sub.1 u) (below.1 u),
      v.stamp d,v.stamp mem]
  exact (pw.1 _ e).le

theorem highest (c : Contacts h t j ps) (m : p ∈ a.ring) :
    a.parent p = none ↔ a.set p ∈ maxima s Z t j := by
  obtain ⟨x,u,w⟩ := v.witness m
  rw [w,List.head?_eq_none_iff,maxima_at_cuts,mem_filter,and_iff_right (v.here s Z m)]
  constructor
  · intro nil K k sub
    by_contra ne
    obtain ⟨q,d,rfl⟩ := v.covers k
    have mem := (v.up c m u).mpr ⟨d,Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩⟩
    simp [nil] at mem
  · intro top
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q mem
    obtain ⟨d,sub⟩ := (v.up c m u).mp mem
    exact (Finset.ssubset_iff_subset_ne.mp sub).2 (top _ (v.here s Z d) sub.1)

theorem below (c : Contacts h t j ps) (m : p ∈ a.ring) (d : q ∈ a.ring) :
    a.parent p = some q ↔ a.set p ∈ wallKids s Z t j (a.set q) := by
  refine ⟨fun e => (v.upward c m e).2,fun child => ?_⟩
  have a1 := (c.src.wallKids_child (v.here s Z d)).mp child
  cases e : a.parent p with
  | none =>
    have top := (v.highest c m).mp e
    rw [maxima_at_cuts,mem_filter] at top
    exact ((Finset.ssubset_iff_subset_ne.mp a1.2.1).2 (top.2 _ (v.here s Z d) a1.2.1.1)).elim
  | some z =>
    obtain ⟨w,k⟩ := v.upward c m e
    have a2 := (c.src.wallKids_child (v.here s Z w)).mp k
    exact congrArg some (v.inj w d (Subset.antisymm
      (a2.2.2 _ (v.here s Z d) a1.2.1) (a1.2.2 _ (v.here s Z w) a2.2.1)))

end Valid
end UMP.UnitSearch.Atlas
