import UMP.WallPortColumn

/-! # Converse for numerical entries in the directed contact list

A nonzero descriptor cannot touch a private entrance. At an ordinary
crossing, different address groups rule out the same-child mask. At
the anchor the spoke has already been masked.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Stream.Bands Sum Matrix
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j k i : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {H C : Wall n r N} {prev : Cache n r N F}
    {x y : Node n r N} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))} {fuel : ℕ}
    {u v u' v' : PointAt s Z t j H prev}
    {a d : Stream.Address n r N} {h : Completed A s Z}
    {ps : List (Frozen.Pivot (Node n r N))}
    {β : Test n r N F}

abbrev cell (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (prev : Cache n r N F) (k : ℕ) :=
  portAt s Z t j H (table s Z t j H prev) k

private theorem active_cell (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (nz : (cell s Z t j H prev k u).value ≠ 0) :
    let xs := table s Z t j H prev
    later (Plan.step xs) u = false ∧ pin s Z t j H xs (project (owner xs) u) = false := by
  intro xs
  rcases u with i|i|b
  · change (xs.get i).enter.value ≠ 0 at nz
    change decide ((xs.get i).index - 1 ≠ 0) = false ∧
      pin s Z t j H xs (inl (xs.get i).owner) = false
    rcases (mem_table c cut).mp (xs.get_mem i) with ⟨e,_,eq⟩|⟨K,_,l,o,_,eq⟩ <;>
      rw [← eq] at nz ⊢
    · exact ⟨rfl,rfl⟩
    by_cases one : l = 1
    · subst l
      by_cases yes : lookupTip s Z t j H ∈ K
      · simp [Records.materialize,entrance,yes] at nz
      · simp [Records.materialize,pin,yes]
    · simp [Records.materialize,entrance,one] at nz
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

private theorem exit_group (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (port : cell s Z t j H prev k u = Stream.read s Z t j H prev a)
    (key : collapseKey (table s Z t j H prev) (project (owner (table s Z t j H prev)) u) =
      inl (inr C,true)) : Stream.group a = inr C := by
  rcases u with i|i|b
  · exact Bool.noConfusion (Prod.mk.inj (Sum.inl.inj key)).2
  case inr.inr => contradiction
  let p := (table s Z t j H prev).get i
  have own : p.owner = inr C := (Prod.mk.inj (Sum.inl.inj key)).1
  have wire : p.exit.wire = Wire.joint C p.index :=
    congrArg (fun q => q.exit.wire) (table_child c cut (List.get_mem _ i) own).2.2.symm
  change p.exit = _ at port
  rw [port] at wire
  rcases a with ⟨i,b⟩|⟨K,_|⟨l,R⟩⟩
  · contradiction
  · by_cases yes : lookupTip s Z t j H ∈ K <;>
      simp [Stream.read,entrance,yes] at wire
  · exact congrArg Sum.inr (Wire.joint.inj wire).1

private theorem away
    (port : cell s Z t j H prev k u = Stream.read s Z t j H prev a)
    (nz : (cell s Z t j H prev k u).value ≠ 0) :
    collapseKey (table s Z t j H prev) (project (owner (table s Z t j H prev)) u) ≠
      inr false := by
  intro eq
  rcases u with i|i|(_|_) <;> try contradiction
  rw [port] at nz
  have wire : (Stream.read s Z t j H prev a).wire = Wire.anchor :=
    congrArg Port.wire port.symm
  rcases a with ⟨i,b⟩|⟨K,_|⟨l,R⟩⟩
  · contradiction
  · by_cases yes : lookupTip s Z t j H ∈ K
    · simp [Stream.read,entrance,yes] at nz
    · simp [Stream.read,entrance,yes] at wire
  · contradiction

private theorem no_clash {z w : EndKey n r N} {tip : Node n r N}
    (left : z ≠ inr false) (right : w ≠ inr false)
    (sep : ∀ C, z = inl (inr C,true) → w = inl (inr C,true) → False) :
    clash tip z w = false := by
  rcases z with ⟨e|C,(_|_)⟩|(_|_) <;>
    rcases w with ⟨f|D,(_|_)⟩|(_|_) <;> first | rfl | contradiction | skip
  exact decide_eq_false (fun eq => sep C rfl (eq ▸ rfl))

private theorem off_test (nu : u ≠ Probe.test _) :
    project (owner (table s Z t j H prev)) u ≠ probe (table s Z t j H prev) := by
  rcases u with i|i|(_|_) <;> first | exact (nu rfl).elim | simp [Shell.Chain.project,probe]

private theorem fields {M : Matrix (Node n r N) (Node n r N) F} {p q : Port n r N F}
    (nz : productAt M p q ≠ 0) : p.value ≠ 0 ∧ q.value ≠ 0 := by
  constructor <;> intro eq <;> exact nz (by simp [productAt,eq])

theorem cell_numeric (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (nu : u ≠ Probe.test _) (nv : v ≠ Probe.test _)
    (nz : productAt (Matrix.of (tightTable s Z t j ps))
      (cell s Z t j H prev k u) (cell s Z t j H prev k v) ≠ 0)
    (clear : let xs := table s Z t j H prev
      clash (lookupTip s Z t j H) (collapseKey xs (project (owner xs) u))
        (collapseKey xs (project (owner xs) v)) = false) :
    expandedTest s Z t j H ps (table s Z t j H prev) k β u v =
      productAt (Matrix.of (tightTable s Z t j ps))
        (cell s Z t j H prev k u) (cell s Z t j H prev k v) := by
  have sub : ∀ p ∈ table s Z t j H prev, p ∈ table s Z t j H prev := fun _ m => m
  obtain ⟨a,b⟩ := active_cell c cut (u := u) (fields nz).1
  obtain ⟨d,e⟩ := active_cell c cut (u := v) (fields nz).2
  simp only [expandedTest,physical,expanded,of_apply,a,d,Bool.false_eq_true,ite_false,
    installPin,b,e]
  rw [numeric_contact _ _ _ _ _ _ _ _ _ _ _ (off_test nu) (off_test nv),clear,
    ite_eq_right (by decide),projected_column c cut sub a,projected_column c cut sub d,
    productAt,cell,portAt_column,portAt_column]


theorem cross_cell (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (nu : u ≠ Probe.test _) (nv : v ≠ Probe.test _)
    (member : (a,d) ∈ Stream.cells s Z t j H prev)
    (left : Stream.read s Z t j H prev a = cell s Z t j H prev k u)
    (right : Stream.read s Z t j H prev d = cell s Z t j H prev k v)
    (nz : productAt (Matrix.of (tightTable s Z t j ps))
      (Stream.read s Z t j H prev a) (Stream.read s Z t j H prev d) ≠ 0) :
    expandedTest s Z t j H ps (table s Z t j H prev) k β u v =
    productAt (Matrix.of (tightTable s Z t j ps))
      (Stream.read s Z t j H prev a) (Stream.read s Z t j H prev d) := by
  rw [left,right] at nz ⊢
  apply cell_numeric c cut nu nv nz
  apply no_clash (away left.symm (fields nz).1) (away right.symm (fields nz).2)
  intro C l r
  exact (Stream.mem_cells.mp member).2.2.1 ((exit_group c cut left.symm l).trans
    (exit_group c cut right.symm r).symm)

theorem spoke_cell (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (nv : v ≠ Probe.test _)
    (right : Stream.read s Z t j H prev d = cell s Z t j H prev k v)
    (nz : (if hiddenExit (lookupTip s Z t j H) (Stream.read s Z t j H prev d)
      then 0 else productAt (Matrix.of (tightTable s Z t j ps))
        (Records.anchor s Z t j H) (Stream.read s Z t j H prev d)) ≠ 0) :
    expandedTest s Z t j H ps (table s Z t j H prev) k β (Probe.anchor _) v =
    if hiddenExit (lookupTip s Z t j H) (Stream.read s Z t j H prev d)
      then 0 else productAt (Matrix.of (tightTable s Z t j ps))
        (Records.anchor s Z t j H) (Stream.read s Z t j H prev d) := by
  rw [right] at nz ⊢
  split at nz
  · contradiction
  rename_i ok
  rw [ite_eq_right ok]
  apply cell_numeric (k := k) (u := Probe.anchor _) c cut (by simp [Probe.test,Probe.anchor]) nv nz
  have sub : ∀ p ∈ table s Z t j H prev, p ∈ table s Z t j H prev := fun _ mem => mem
  have early := (active_cell c cut (u := v) (fields nz).2).1
  rcases portAt_cases c cut sub early (off_test nv) k with ⟨_,key⟩|⟨p,mp,b,port,key,first⟩
  · exact (away right.symm (fields nz).2 key).elim
  · have hidden := Bool.eq_false_iff.mpr ok
    rw [cell,port,hidden_mask c cut mp first] at hidden
    dsimp only
    rw [key]
    exact hidden

end UMP.HI.PhaseLink.Reduced.Static.Join
