import UMP.WallTwinWalk

/-!
# Invariant of the stack traversal

All parents still on the stack have a common color for every coloring
that respects the emitted live edges. Only from an empty stack can a new
root be started.
-/
namespace UMP.Shell.TreeTransfer.Twins.Walk
open TreeBasis
variable {C : Type} {l : List (C × C)} {on : C → Bool}

def Fixed (on : C → Bool) (out : List (C × C)) (c : C → Prop) : Prop :=
  ∀ x y, (x,y) ∈ out → on x = true → on y = true → c x = c y

def Settled (l : List (C × C)) (on : C → Bool) (s : State C) (c : C → Prop) : Prop :=
  ∀ x y, x ∉ s.unseen → y ∉ s.unseen → tree l x y → on x = true → on y = true → c x = c y

def Stack (q : List (C × C)) (c : C → Prop) : Prop :=
  ∀ x y u v, (x,y) ∈ q → (u,v) ∈ q → c y = c v

structure Good (l : List (C × C)) (on : C → Bool) (s : State C) : Prop where
  fresh : ∀ x ∈ s.unseen, on x = true → x ∈ s.roots
  pending : ∀ x y, (x,y) ∈ s.todo → y ∉ s.unseen ∧ on y = true ∧ tree l x y
  border : ∀ x y, x ∈ s.unseen → y ∉ s.unseen → tree l x y → on y = true → (x,y) ∈ s.todo
  unique : (s.out.map Prod.fst).Nodup
  emit : ∀ x y, (x,y) ∈ s.out → x ∉ s.unseen ∧ on y = true ∧ tree l x y
  leaf : ∀ x, x ∉ s.unseen → on x = false → ∃ y, (x,y) ∈ s.out ∧ on y = true
  color : ∀ c, Fixed on s.out c → Settled l on s c ∧ Stack s.todo c

variable [DecidableEq C] {s : State C} {u v : C}

/-- Common argument for discovering either a root or a child. -/
theorem Good.discover (h : Good l on s) (hu : u ∈ s.unseen)
    {q : List (C × C)} {r : List C} {out : List (C × C)}
    (qsub : ∀ a ∈ q, a ∈ s.todo)
    (rem : ∀ x y, x ≠ u → (x,y) ∈ s.todo → (x,y) ∈ q)
    (roots : ∀ x, x ≠ u → x ∈ s.roots → x ∈ r)
    (sub : ∀ a ∈ s.out, a ∈ out)
    (nd : (out.map Prod.fst).Nodup)
    (sent : ∀ x y, (x,y) ∈ out → (x ≠ u → x ∉ s.unseen) ∧ on y = true ∧ tree l x y)
    (dead : on u = false → ∃ y, (u,y) ∈ out ∧ on y = true)
    (equal : ∀ c, Fixed on out c → on u = true → Stack s.todo c →
      ∀ x y, (x,y) ∈ s.todo → c u = c y) :
    Good l on (visit (neighbors l) on ⟨s.unseen,q,r,out⟩ u) := by
  simp only [visit]
  refine ⟨?_,?_,?_,nd,?_,?_,?_⟩
  · intro x m live
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp m
    exact roots x ne (h.fresh x m live)
  · intro x y m
    rcases List.mem_append.mp m with a|b
    · obtain ⟨live,n,rfl⟩ := (links_iff (neighbors l) on).mp a
      exact ⟨Finset.notMem_erase _ _,live,(neighbors_iff l _ _).mp n⟩
    · obtain ⟨seen,live,edge⟩ := h.pending _ _ (qsub _ b)
      exact ⟨fun m => seen (Finset.mem_erase.mp m).2,live,edge⟩
  · intro x y mx my e ly
    obtain ⟨ne,mx⟩ := Finset.mem_erase.mp mx
    by_cases eq : y = u
    · subst y
      exact List.mem_append_left _ ((links_iff (neighbors l) on).mpr ⟨ly,(neighbors_iff l _ _).mpr e,rfl⟩)
    · exact List.mem_append_right _ (rem x y ne (h.border _ _ mx
        (fun m => my (Finset.mem_erase.mpr ⟨eq,m⟩)) e ly))
  · intro x y m
    obtain ⟨seen,rest⟩ := sent x y m
    exact ⟨fun z => (Finset.mem_erase.mp z).elim seen,rest⟩
  · intro x seen off
    by_cases eq : x = u
    · subst x
      exact dead off
    obtain ⟨y,m,ly⟩ := h.leaf x (fun m => seen (Finset.mem_erase.mpr ⟨eq,m⟩)) off
    exact ⟨y,sub _ m,ly⟩
  · intro c fixed
    obtain ⟨old,stack⟩ := h.color c (fun x y m => fixed x y (sub _ m))
    have next := fun live => equal c fixed live stack
    constructor
    · intro x y sx sy edge lx ly
      by_cases ex : x = u
      · subst x
        by_cases ey : y = u
        · exact congrArg c ey.symm
        exact next lx u y (h.border u y hu
          (fun m => sy (Finset.mem_erase.mpr ⟨ey,m⟩)) edge ly)
      have prev : x ∉ s.unseen := fun m => sx (Finset.mem_erase.mpr ⟨ex,m⟩)
      by_cases ey : y = u
      · subst y
        exact (next ly u x (h.border _ _ hu prev (Or.symm edge) lx)).symm
      exact old x y prev (fun m => sy (Finset.mem_erase.mpr ⟨ey,m⟩)) edge lx ly
    · intro i j x y ij xy
      rcases List.mem_append.mp ij with a|b <;> rcases List.mem_append.mp xy with d|e
      · rw [((links_iff (neighbors l) on).mp a).2.2,((links_iff (neighbors l) on).mp d).2.2]
      · rw [((links_iff (neighbors l) on).mp a).2.2]
        exact next ((links_iff (neighbors l) on).mp a).1 x y (qsub _ e)
      · rw [((links_iff (neighbors l) on).mp d).2.2]
        exact (next ((links_iff (neighbors l) on).mp d).1 i j (qsub _ b)).symm
      · exact stack i j x y (qsub _ b) (qsub _ e)


theorem Good.step_ok (h : Good l on s) : Good l on (step (neighbors l) on s) := by
  unfold step
  split
  · rename_i x y q hq
    have top : (x,y) ∈ s.todo := by rw [hq]; exact List.mem_cons_self
    obtain ⟨_,live,edge⟩ := h.pending x y top
    have sub : ∀ a ∈ q, a ∈ s.todo := by
      rw [hq]
      exact fun a m => List.mem_cons_of_mem _ m
    have rem : ∀ i j, i ≠ x → (i,j) ∈ s.todo → (i,j) ∈ q := by
      rw [hq]
      intro i j ne m
      exact (List.mem_cons.mp m).resolve_left (fun k => ne (Prod.mk.inj k).1)
    split
    · rename_i fresh
      refine h.discover fresh sub rem (fun _ _ m => m)
        (fun _ m => List.mem_cons_of_mem _ m) ?_ ?_ ?_ ?_
      · rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,h.unique⟩
        rintro m
        obtain ⟨⟨u,v⟩,mem,eq⟩ := List.mem_map.mp m
        change u = x at eq
        subst u
        exact (h.emit x v mem).1 fresh
      · intro i j m
        rcases List.mem_cons.mp m with eq|m
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact ⟨fun ne => (ne rfl).elim,live,edge⟩
        · obtain ⟨seen,rest⟩ := h.emit i j m
          exact ⟨fun _ => seen,rest⟩
      · exact fun _ => ⟨y,List.mem_cons_self,live⟩
      · exact fun c fixed lx stack i j m =>
          (fixed x y List.mem_cons_self lx live).trans (stack _ _ i j top m)
    · rename_i seen
      refine ⟨h.fresh,fun i j m => h.pending i j (sub _ m),?_,h.unique,h.emit,h.leaf,?_⟩
      · intro i j hi hj e lj
        exact rem _ _ (fun eq => seen (eq ▸ hi)) (h.border _ _ hi hj e lj)
      · intro c k
        obtain ⟨settled,stack⟩ := h.color c k
        exact ⟨settled,fun i j a b m n => stack i j a b (sub _ m) (sub _ n)⟩
  · rename_i hq
    split
    · exact h
    · rename_i x r hr
      have drop (i : C) (ne : i ≠ x) (m : i ∈ s.roots) : i ∈ r := by
        rw [hr] at m
        exact (List.mem_cons.mp m).resolve_left ne
      split
      · rename_i fresh
        refine h.discover fresh.1 (fun _ m => m) (fun _ _ _ m => m) drop
          (fun _ m => m) h.unique ?_ ?_ ?_
        · exact fun i j m => ⟨fun _ => (h.emit i j m).1,(h.emit i j m).2⟩
        · exact fun off => (Bool.false_ne_true (off.symm.trans fresh.2)).elim
        · intro c k live stack i j m
          rw [hq] at m
          contradiction
      · rename_i skip
        refine ⟨?_,h.pending,h.border,h.unique,h.emit,h.leaf,h.color⟩
        intro i m live
        exact drop i (fun eq => skip (eq ▸ And.intro m live)) (h.fresh i m live)

theorem Good.run_ok (h : Good l on s) (n : ℕ) : Good l on (run (neighbors l) on n s) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih h.step_ok

end UMP.Shell.TreeTransfer.Twins.Walk
