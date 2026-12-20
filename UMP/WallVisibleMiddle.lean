import UMP.WallVisibleFirst

namespace UMP.HI.PhaseLink.Reduced.Static.Visible
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Face.Stair Face.Stair.Layout Shell.HubCut Shell.TreeBasis
open Records
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {j : ℕ} {ps : List (Frozen.Pivot (Node n r N))}
    {H C : Wall n r N} {prev : Cache n r N F} {k : ℕ}

/-!
When the starting level equals the middle, no positive child can fit.
Every direct pair is its own edge and shares one row, the actual starting
row, with both ends of every other pair. There is no arbitrary choice of
an already reachable predecessor.
-/
open Records.Plan Shell.Chain

variable {rows : List (Records.Pair n r N F)} {p : Records.Pair n r N F}

section
variable (rows)

abbrev MidVertex := Fin (rows.length + rows.length)

def mid (i : Fin rows.length) (b : Bool) : MidVertex rows :=
  finSumFinEquiv (if b then .inr i else .inl i)

def midPort : MidVertex rows → End n r N F :=
  let a := rows.toArray
  let atIndex := fun i : Fin rows.length => a[i.val]'(by simp only [a,List.size_toArray]; exact i.isLt)
  fun u => Sum.elim (fun i => (atIndex i,false)) (fun i => (atIndex i,true))
    (finSumFinEquiv.symm u)

def middleEdges : List (MidVertex rows × MidVertex rows) :=
  (List.finRange rows.length).map (fun i => (mid rows i false,mid rows i true))

omit [Field F] in
theorem midPort_eq (i : Fin rows.length) (b : Bool) :
    midPort rows (mid rows i b) = (rows.get i,b) := by
  simp only [midPort,mid,Equiv.symm_apply_apply]
  cases b <;> simp

omit [Field F] in
theorem mid_cover (u : MidVertex rows) : ∃ i b, mid rows i b = u := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective u
  rcases x with i|i
  · exact ⟨i,false,rfl⟩
  · exact ⟨i,true,rfl⟩

omit [Field F] in
theorem middle_edge (u v : MidVertex rows) :
    tree (middleEdges rows) u v ↔ ∃ i b, u = mid rows i b ∧ v = mid rows i (!b) := by
  constructor
  · rintro (a|b)
    · obtain ⟨i,_,eq⟩ := List.mem_map.mp a
      exact ⟨i,false,congrArg Prod.fst eq.symm,congrArg Prod.snd eq.symm⟩
    · obtain ⟨i,_,eq⟩ := List.mem_map.mp b
      exact ⟨i,true,congrArg Prod.snd eq.symm,congrArg Prod.fst eq.symm⟩
  · rintro ⟨i,(_|_),rfl,rfl⟩
    · exact .inl (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)

end

def midCoeff (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (ps : List (Frozen.Pivot (Node n r N))) (x : End n r N F) :=
  launch s Z t j H ps (label (x.1,!x.2))

def middle (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (ps : List (Frozen.Pivot (Node n r N)))
    (rows : List (Records.Pair n r N F)) : Packet n r N F :=
  let x := midPort rows
  ⟨rows.length + rows.length,
    fun i => (∅ : UnitColumn F).insert 0 (midCoeff s Z t j H ps (x i)),
    fun i => live s Z t j H (label (x i)),middleEdges rows,
    fun i => (side (x i)).value,fun e => [(x e.src).1]⟩

theorem middle_size (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (ps : List (Frozen.Pivot (Node n r N)))
    (rows : List (Records.Pair n r N F)) :
    let g := middle s Z t j H ps rows
    g.size = 2 * rows.length ∧ g.edges.length = rows.length ∧
      (∑ i, (g.col i).keys.length) = g.size := by
  simp [middle,middleEdges,UnitColumn.length_keys,UnitColumn.size_insert,two_mul]
  exact card_univ.trans (Fintype.card_fin _)

theorem middle_coeff (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) (ps : List (Frozen.Pivot (Node n r N)))
    (rows : List (Records.Pair n r N F)) (u : MidVertex rows) (m : ℕ) :
    (middle s Z t j H ps rows).coeff u m =
      if m = 0 then midCoeff s Z t j H ps (midPort rows u) else 0 := by
  by_cases e : m = 0 <;> simp [Packet.coeff,middle,e,Ne.symm]

variable [DecidableEq F] {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {v₁ v₂ : Node n r N}

section
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j v₁ v₂)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (midpoint : beginAt s Z t j H = t.tick H)

include h good bound hit cut valid midpoint

theorem middle_grade (mp : p ∈ table s Z t j H prev) (b : Bool) :
    (side (p,b)).grade = beginAt s Z t j H + 1 := by
  obtain ⟨e,f,g,u,_⟩ := table_bounded h good bound hit cut valid mp
  cases b
  · change p.enter.grade = _
    omega
  · change p.exit.grade = _
    omega

theorem middle_direct (mp : p ∈ table s Z t j H prev) :
    ∃ e ∈ directIds s Z t j H, direct s Z t j e = p := by
  have c := scheduleLog_contacts h good bound hit
  have grade := middle_grade h good bound hit cut valid midpoint mp false
  rcases (mem_table c cut).mp mp with q|⟨K,ch,l,a,m,rfl⟩
  · exact q
  have late := (enter_later h good bound hit cut valid ch m).1
  change (entrance s Z t j H K l).grade = _ at grade
  omega

theorem middle_rows {l : ℕ} (hi : 0 < l) :
    ((bucket s Z t j H prev l 0).filter (fun x => x.2)).map Prod.fst =
      table s Z t j H prev := by
  let f := Stream.frame s Z t j H prev
  have all : bucket s Z t j H prev l 0 = Stream.Bands.ends f := by
    simp only [bucket,Stream.Bands.prepare,Stream.Bands.Index.get,
      Stream.Bands.Buckets.lookup _ l 0 hi]
    apply List.filter_eq_self.mpr
    rintro ⟨q,b⟩ m
    have mq : q ∈ table s Z t j H prev := Stream.Bands.mem_ends.mp m
    exact beq_iff_eq.mpr ((Stream.Bands.Buckets.idx_eq hi).mpr
      (middle_grade h good bound hit cut valid midpoint mq b))
  rw [all,Stream.Bands.ends]
  change ((f.records.flatMap (fun p => [(p,false),(p,true)])).filter
    (fun x => x.2)).map Prod.fst = f.records
  generalize f.records = xs
  induction xs with
  | nil => rfl
  | cons q xs ih => simp [ih]

theorem middle_displays :
    let g := middle s Z t j H (ds.map Step2.pivot) (table s Z t j H prev)
    Traversal.Displays g.live g.image := by
  let rows := table s Z t j H prev
  let g := middle s Z t j H (ds.map Step2.pivot) rows
  let key' (u : MidVertex rows) := label (midPort rows u)
  have c := scheduleLog_contacts h good bound hit
  have nd : rows.Nodup := table_nodup c cut valid
  have mem (u : MidVertex rows) : (midPort rows u).1 ∈ rows := by
    obtain ⟨i,b,rfl⟩ := mid_cover rows u
    rw [midPort_eq]
    exact rows.get_mem i
  have original (u : MidVertex rows) :
      origin s Z t j H prev (key' u) = some (midPort rows u) := by
    apply origin_label c cut (mem u)
    have gr := middle_grade h good bound hit cut valid midpoint (mem u) (midPort rows u).2
    exact (first_spec h good bound hit cut valid (mem u) gr).1
  have inj : Function.Injective key' := by
    intro u v eq
    have e := Option.some.inj ((original u).symm.trans
      ((congrArg (origin s Z t j H prev) eq).trans (original v)))
    obtain ⟨i,b,rfl⟩ := mid_cover rows u
    obtain ⟨q,d,rfl⟩ := mid_cover rows v
    rw [midPort_eq,midPort_eq] at e
    obtain ⟨eq',rfl⟩ := Prod.mk.inj e
    rw [List.nodup_iff_injective_get.mp nd eq']
  have val : g.image = fun i => value s Z t j H prev (key' i) := by
    funext i
    exact congrArg Port.value (label_spec c cut (mem i)).2.symm
  change Traversal.Displays g.live g.image
  rw [val]
  exact displays c cut valid inj fun i => (label_spec c cut (mem i)).1

end

end UMP.HI.PhaseLink.Reduced.Static.Visible
