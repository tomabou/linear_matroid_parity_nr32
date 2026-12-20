import UMP.UnitHIForkLoop

/-! # The guarded HI fork computed by a scalar program

The cost of finding the exits is paid for entirely by newly assigned
labels. The reflected suffixes are specifications for the following
steps, and their materialization is outside this bill. -/
namespace UMP.UnitCost.HIFork
open HI HI.Config Finset

variable {F V : Type} [Field F] [DecidableEq F] [DecidableEq V] [Fintype V]
    {n r m k : ℕ} {s : State V F} {c : Config V} {f : Fork V} {x y : V}
    (A : PairMatrix F r n) (e : V ≃ Fin m)

def exits (c : Config V) (s : State V F) (x y : V) :=
  code.run A (view e c s,ids e x y)

theorem exits_spec (bank : c.Bank) (h : c.MergeScan s k x y)
    (found : s.fork x y = some f) :
    let z := exits A e c s x y
    z.1 = ids e f.left f.right ∧ z.2 ≤ 816*(incoming s f.arms).card := by
  have ok := h.step.ready.good
  have forest := ok.2.2.1
  obtain ⟨lx,ly,_⟩ := h.contacts bank
  have px := forest.simple _ lx
  have py := forest.simple _ ly
  have lu := forest.tracked.exits.last found
  have lv := forest.tracked.exits.right found
  obtain ⟨same,⟨a,p,ep,_⟩,⟨b,q,eq,_⟩,hi,lo⟩ := s.fork_spec found
  have hp : f.high = p := by
    rw [ep] at px hi
    exact hi.trans (suffix_of_simple px)
  have hq : f.low = q := by
    rw [eq] at py lo
    exact lo.trans (suffix_of_simple py)
  have left : ToJoint s f.left x f.high :=
    ⟨lx,⟨a,by rw [hp,ep]⟩,fun z hz he =>
      fork_misses found px py he.symm (List.mem_append_left _ hz)⟩
  have right : ToJoint s f.right y f.low :=
    ⟨ly,⟨b,by rw [hq,eq]⟩,fun z hz he =>
      fork_misses found px py (same.trans he).symm (List.mem_append_right _ hz)⟩
  have apart : ∀ i ∈ f.high, ∀ j ∈ f.low, s.block i ≠ s.block j := by
    intro i mi j mj
    exact (forest.fork_sides lx ly found).1 _ mi j (tail_sub (lo ▸ mj))
  have dis : Disjoint (incoming s f.high) (incoming s f.low) :=
    Finset.disjoint_left.mpr fun {i} mi mj => apart i (List.mem_toFinset.mp (mem_filter.mp mi).1)
      i (List.mem_toFinset.mp (mem_filter.mp mj).1) rfl
  have cnt : (incoming s f.arms).card =
      (incoming s f.high).card + (incoming s f.low).card := by
    rw [incoming,Fork.arms,List.toFinset_append,filter_union]
    exact card_union_of_disjoint dis
  have fuel : (incoming s f.arms).card ≤ (List.range m).length := by
    rw [List.length_range,← Fintype.card_fin m,← Fintype.card_congr e]
    exact card_le_univ _
  have diff : s.block x ≠ s.block y := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sep,_⟩ := h
    exact bne_iff_ne.mp sep
  have pos : 0 < (incoming s f.arms).card := by
    obtain ⟨l,r⟩ := pushRight bank ok left right lu lv same diff
    cases dir : c.moveRight s x y with
    | true =>
      obtain ⟨_,_,_,_,_,lt⟩ := right.climb (l dir) bank ok
      omega
    | false =>
      obtain ⟨_,_,_,_,_,lt⟩ := left.climb (r dir) bank ok
      omega
  obtain ⟨ans,cost⟩ := loop_spec A e bank ok lu lv same (ids e x y) (List.range m)
    left right apart (cnt ▸ fuel)
  have sz : (view e c s).size = m := by simp [view]
  dsimp only [exits,code,Code.run]
  rw [sz]
  change (loop A e (view e c s) (ids e x y) (List.range m) x y).1 = _ ∧
    5 + (loop A e (view e c s) (ids e x y) (List.range m) x y).2 ≤ _
  exact ⟨ans,by omega⟩

def labels (s : State V F) := Finset.univ.filter (fun z => s.labeled z = true)

theorem arrival_credit (bank : c.Bank) (h : c.MergeScan s k x y)
    (found : s.fork x y = some f) :
    (labels s).card + (incoming s f.arms).card ≤ (labels (c.merge s k x y)).card := by
  have dis : Disjoint (labels s) (incoming s f.arms) := by
    refine Finset.disjoint_left.mpr fun {z} hz mz => ?_
    exact Bool.noConfusion ((mem_filter.mp hz).2.symm.trans (mem_filter.mp mz).2)
  rw [← card_union_of_disjoint dis]
  refine card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases mem_union.mp hz with l|arr
  · exact (h.stable bank (mem_filter.mp l).2).1
  obtain ⟨mem,un⟩ := mem_filter.mp arr
  have arms := List.mem_toFinset.mp mem
  by_cases eq : f.left = f.right
  · obtain ⟨g,p⟩ := (h.found bank found).2 eq
    rw [p.merge found]
    let w := s.pivot (c.step s f g)
    change (w.labeled z || (w.batch c f).contains z) = true
    cases e : w.labeled z <;> simp [State.batch_mem,arms,e]
  · rw [reuse_eq eq found]
    change (s.labeled z || (s.batch c f).contains z) = true
    simp [State.batch_mem,arms,un]

end UMP.UnitCost.HIFork
