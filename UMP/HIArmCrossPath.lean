import UMP.HIArmCrossJoin
import UMP.HIArmPartsSeal

/-!
# Local premises sufficient for a decomposition of the stored path

Only the next fragment needs a parent bound. The larger parent ranks
in the rest of the arm follow by induction. Disjointness, endpoint
membership, labels within fragments and all exceptions to their rank
bounds come from the executed search.
-/

namespace UMP.HI.Reverse
open Config Finset
variable {V F : Type} [DecidableEq V] [Field F]
    {t : State V F} {c : Config V} {x y z w u v a b : V} {P : List V} {U : Finset V}

structure InnerPiece (t : State V F) (x : V) : Prop where
  labeled : t.labeled x = true
  live : t.retired x = false
  odd : Odd (t.frag x).toFinset.card
  inner : Rigid t ((t.frag x).toFinset.erase x)

theorem InnerPiece.single (l : t.labeled x = true) (r : t.retired x = false)
    (e : t.frag x = [x]) : InnerPiece t x := by
  refine ⟨l,r,by simp [e],?_⟩
  simpa [e] using Rigid.empty t

theorem InnerPiece.piece (h : InnerPiece t x) (parts : c.ArmParts t) (seals : c.ArmSeals t) :
    Piece c t x := by
  have p := parts _ h.labeled h.live
  refine ⟨p.endpoint,fun _ m => (p.member m).1,?_,h.odd,h.inner⟩
  intro u hu
  rcases le_or_gt (c.rank t u) (c.rank t x) with le|gt
  · exact .inl le
  · exact .inr fun _ e => (seals _ h.labeled h.live).no_exit hu gt e

/-- Local data along the actual decomposition, from root to contact.
The head of the next fragment may have parent z provided it misses z. -/
inductive SplitArm (c : Config V) (t : State V F) : V → V → List V → Prop
  | last {x : V} (piece : InnerPiece t x) : SplitArm c t x x (t.frag x)
  | cons {z a w x : V} {P : List V} (piece : InnerPiece t z)
      (known : t.known a = true) (parent : t.parent a = z)
      (lt : c.rank t z < c.rank t w) (after : Later c t z (t.frag w).toFinset)
      (tail : SplitArm c t w x P) : SplitArm c t z x (t.frag z ++ a :: P)

theorem SplitArm.bound (h : SplitArm c t z x P) : c.rank t z ≤ c.rank t x := by
  induction h with
  | last => exact le_rfl
  | cons _ _ _ lt _ _ ih => exact lt.le.trans ih

theorem SplitArm.later (h : SplitArm c t w x P) (lt : c.rank t z < c.rank t w)
    (after : Later c t z (t.frag w).toFinset) : Later c t z P.toFinset := by
  induction h generalizing z with
  | last => exact after
  | cons _ known parent inc next _ ih =>
    intro v hv
    rw [List.toFinset_append,List.toFinset_cons] at hv
    rcases mem_union.mp hv with m|m
    · exact after v m
    suffices t.known v = true ∧ c.rank t z < c.rank t (t.parent v) by
      exact ⟨this.1,this.2.le,fun eq => (this.2.ne (congrArg (c.rank t) eq.symm)).elim⟩
    rcases mem_insert.mp m with rfl|m
    · exact ⟨known,by rwa [parent]⟩
    · have r := ih inc next v m
      exact ⟨r.1,lt.trans_le r.2.1⟩

theorem SplitArm.segments (h : SplitArm c t z x P) (parts : c.ArmParts t)
    (seals : c.ArmSeals t) (nd : P.Nodup) : Segments c t x P.toFinset := by
  induction h with
  | last p => exact .last (p.piece parts seals)
  | cons p known parent lt next tail ih =>
    rw [List.toFinset_append,List.toFinset_cons]
    obtain ⟨_,nd,d⟩ := List.nodup_append.mp nd
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    refine .cons ⟨p.piece parts seals,lt.trans_le tail.bound,?_,?_,known,parent,
      tail.later lt next⟩ (ih nd)
    · rw [← List.toFinset_cons]
      exact disjoint_left.mpr fun _ m n => d _ (List.mem_toFinset.mp m) _ (List.mem_toFinset.mp n) rfl
    · exact fun m => miss (List.mem_toFinset.mp m)

variable [Fintype V] [DecidableEq F]

omit [Fintype V] [DecidableEq F] in
theorem Segments.endpoint (h : Segments c t x U) : x ∈ U := by
  induction h with
  | last p => exact List.mem_toFinset.mpr p.tip
  | cons _ _ ih => exact mem_union_right _ (mem_insert_of_mem ih)

theorem Segments.erase (h : Segments c t x U) (core : c.Core t) :
    Rigid t (U.erase x) := by
  induction h with
  | last p => exact p.inner
  | @cons z a x U p l ih =>
    have mem := l.endpoint
    have miss := disjoint_right.mp p.apart (mem_insert_of_mem mem)
    have ne : x ≠ a := fun eq => p.fresh (eq ▸ mem)
    have sub : insert a (U.erase x) ⊆ insert a U := insert_subset_insert _ (erase_subset _ _)
    have shrink : PrependPiece c t z a x (U.erase x) :=
      ⟨p.piece,p.earlier,p.apart.mono_right sub,fun m => p.fresh (mem_of_mem_erase m),
        p.known,p.parent,fun _ m => p.later _ (mem_of_mem_erase m)⟩
    have result := shrink.attach (y := x) (W := ∅) core (disjoint_empty_right _)
      (by simp [CrossOrder]) (by simp [Protected]) (by simpa using ih)
    rw [union_empty] at result
    rw [erase_union_distrib,erase_eq_of_notMem miss,erase_insert_of_ne ne.symm]
    exact result

end UMP.HI.Reverse

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Augment Finset
variable {F : Type} [Field F] [DecidableEq F] {n r cap j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (cap+1)) F} {x y : Vertex n r (cap+1)}

theorem hit_cross_order (hs : Independent A s) (bound : 2*n ≤ cap)
    (hit : (execute A s cap k).1 = .hit t j x y) :
    CrossOrder (setup s (Blocks.active A s) cap) t x y
      (t.path x).toFinset (t.path y).toFinset := by
  intro u hu v hv lu lv ru rv adj
  exact (hit_arm_cross hs bound hit (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv)
      lu lv adj).resolve_right (not_or.mpr ⟨ru.not_gt,rv.not_gt⟩)

theorem hit_split_rigid (hs : Independent A s) (bound : 2*n ≤ cap)
    (hit : (execute A s cap k).1 = .hit t j x y)
    (left : ∃ z, SplitArm (setup s (Blocks.active A s) cap) t z x (t.path x))
    (right : ∃ w, SplitArm (setup s (Blocks.active A s) cap) t w y (t.path y)) :
    Rigid t (t.path x ++ t.path y).toFinset := by
  let c := setup s (Blocks.active A s) cap
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  obtain ⟨_,tr⟩ := (hit_data hs bound hit).1.1.2.2.2
  have parts := (hit_live_parts hs bound hit).2
  have seals := ArmSeals.trace (setup_bank bound) ne tr
  have a := outer_data hs bound hit
  obtain ⟨_,l⟩ := left
  obtain ⟨_,r⟩ := right
  rw [List.toFinset_append]
  exact (l.segments parts seals (a.forest.simple _ a.lx)).rigid
    (r.segments parts seals (a.forest.simple _ a.ly)) a.core
    (disjoint_left.mpr fun _ u v => a.diff _ (List.mem_toFinset.mp u) (List.mem_toFinset.mp v))
    (hit_cross_order hs bound hit)

theorem hit_split_completed (hs : Independent A s) (bound : 2*n ≤ cap)
    (hit : (execute A s cap k).1 = .hit t j x y)
    (left : ∃ z, SplitArm (setup s (Blocks.active A s) cap) t z x (t.path x))
    (right : ∃ w, SplitArm (setup s (Blocks.active A s) cap) t w y (t.path y)) :
    Completed A (project s t x y) (Blocks.active A s \ spent (t.path x ++ t.path y)) :=
  hit_rigid_completed hs bound hit (hit_split_rigid hs bound hit left right)

theorem hit_split_shortest (hs : Independent A s) (bound : 2*n ≤ cap)
    (hit : (execute A s cap k).1 = .hit t j x y)
    (left : ∃ z, SplitArm (setup s (Blocks.active A s) cap) t z x (t.path x))
    (right : ∃ w, SplitArm (setup s (Blocks.active A s) cap) t w y (t.path y)) :
    Shortest A s (project s t x y) :=
  hit_shortest hs bound hit ((hit_check hs bound hit).trans
    (rankTest_iff.mpr (hit_split_completed hs bound hit left right).independent))

end UMP.HI.Reverse

namespace UMP.HI.Trial
open Reverse Cover
variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ} {A : PairMatrix F r n}

theorem failure_unsplit (h : solve A = none) :
    let s := (run A).last
    let c := setup s (Blocks.active A s) (2*n+r)
    ∃ t j x y, (execute A s (2*n+r) (r/2)).1 = .hit t j x y ∧
      ∃ v, (v = x ∨ v = y) ∧ ¬∃ z, SplitArm c t z v (t.path v) := by
  intro s c
  obtain ⟨t,j,x,y,hit,M,N,m,n,ne⟩ := failure_two_matchings h
  refine ⟨t,j,x,y,hit,?_⟩
  by_cases l : ∃ z, SplitArm c t z x (t.path x)
  · exact ⟨y,.inr rfl,fun r => ne ((hit_split_rigid (failure h).1
      (Nat.le_add_right _ _) hit l r).path m n)⟩
  · exact ⟨x,.inl rfl,l⟩

end UMP.HI.Trial

namespace UMP.HI.Reverse
open Config Finset
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {t : State V F} {c : Config V} {x y z w u v a b : V}

theorem InnerPiece.triple (l : t.labeled x = true) (r : t.retired x = false)
    (core : c.Core t) (forest : Forest t) (part : c.ArmPart t x)
    (e : t.frag x = [a,b,x]) : InnerPiece t x := by
  have nd : [a,b,x].Nodup := by
    rw [← e]
    exact (forest.simple _ l).sublist part.suffix.sublist
  have odd : Odd (t.frag x).toFinset.card := by
    rw [e,List.toFinset_card_of_nodup nd]
    exact ⟨1,rfl⟩
  have distinct : (a ≠ b ∧ a ≠ x) ∧ b ≠ x := by simpa using nd
  refine ⟨l,r,odd,?_⟩
  have eq : (t.frag x).toFinset.erase x = ({a} : Finset V) ∪ {b} := by
    rw [e]
    ext u
    simp only [mem_erase,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false,
      mem_union,mem_singleton]
    constructor
    · rintro ⟨ne,m|m|m⟩
      · exact .inl m
      · exact .inr m
      · contradiction
    · rintro (rfl|rfl)
      · exact ⟨distinct.1.2,.inl rfl⟩
      · exact ⟨distinct.2,.inr (.inl rfl)⟩
  rw [eq]
  exact Rigid.link (x := a) (y := b) core.bi (by simp [distinct.1.1]) (by simp) (by simp)
    (by simp) (fun _ ma _ mb _ => ⟨mem_singleton.mp ma,mem_singleton.mp mb⟩)
    (by simpa using Rigid.empty t) (by simpa using Rigid.empty t)

/-- In particular every fragment containing a later-ranked vertex is
already internally rigid. The seal forces the immediate three-vertex form. -/
theorem InnerPiece.exceptional (l : t.labeled x = true) (r : t.retired x = false)
    (core : c.Core t) (forest : Forest t) (part : c.ArmPart t x) (closed : c.ArmSeal t x)
    (m : u ∈ t.frag x) (gt : c.rank t x < c.rank t u) : InnerPiece t x := by
  obtain ⟨v,eq,_⟩ := closed _ m gt
  exact .triple l r core forest part eq

end UMP.HI.Reverse
