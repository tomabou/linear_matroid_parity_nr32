import UMP.HIPivotProof
import UMP.HIInnerCore
import UMP.HIHitFree

/-! # The exact independence criterion on a partially normalized hit

A hit supplies a pivot history. Any filter of that history may be eliminated
before testing the mandatory rows and the incoming columns, even if retained
and discarded pairs lie in the same final block. -/

namespace UMP.HI.Peel
open Frozen Finset
variable {V F : Type} [DecidableEq V] [Field F] {B : V → V → F}
    {R C : Finset V} {ps : List (Pivot V)}

theorem free_run_rows (rev : Pivot.Reverse B ps)
    (rows : (ps.map Pivot.row).Nodup) (cols : (ps.map Pivot.col).Nodup)
    (inside : ∀ q ∈ ps, q.row ∈ R ∧ q.col ∈ C) :
    Free (fun x y => B y x) C R ↔ Free (fun x y => Pivot.run B ps y x)
      (C \ (ps.map Pivot.col).toFinset) (R \ (ps.map Pivot.row).toFinset) := by
  induction ps generalizing B R C with
  | nil => simp [Pivot.run]
  | cons p ps ih =>
    obtain ⟨hr,hc⟩ := inside p List.mem_cons_self
    simp only [List.map_cons,List.nodup_cons] at rows cols
    have sub (q) (m : q ∈ ps) : q.row ∈ R.erase p.row ∧ q.col ∈ C.erase p.col := by
      obtain ⟨a,b⟩ := inside q (List.mem_cons_of_mem _ m)
      exact ⟨mem_erase.mpr ⟨fun he => rows.1 (List.mem_map.mpr ⟨q,m,he⟩),a⟩,
        mem_erase.mpr ⟨fun he => cols.1 (List.mem_map.mpr ⟨q,m,he⟩),b⟩⟩
    let q : Pivot V := ⟨p.col,p.row,!p.tipRow⟩
    have elt : q.eliminate (fun x y => B y x) = fun x y => p.eliminate B y x := by
      funext x y
      simp only [q,Pivot.eliminate]
      ring
    rw [free_pivot (p := q) (B := fun x y => B y x) rev.1 hc hr,elt]
    change Free (fun x y => p.eliminate B y x) (C.erase p.col) (R.erase p.row) ↔ _
    rw [ih (rev.2.2.transfer rev.2.1) rows.2 cols.2 sub,
      Pivot.run,List.map_cons,List.map_cons,List.toFinset_cons,List.toFinset_cons]
    apply iff_of_eq
    congr 1 <;> ext z <;> simp [and_assoc,and_comm,and_left_comm]

end UMP.HI.Peel

namespace UMP.HI.Reverse
open Frozen Config Finset Peel
variable {V F : Type} [Field F] [DecidableEq V]
  {A : V → V → F} {base : V → Bool} {O : Set V} {ps : List (Pivot V)}

omit [DecidableEq V] in
theorem Separate.coordinates (sep : Separate O ps) :
    (ps.map Pivot.row).Nodup ∧ (ps.map Pivot.col).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨dist,tail⟩ := List.pairwise_cons.mp sep.apart
    obtain ⟨r,c⟩ := ih ⟨fun q m => sep.reserved q (List.mem_cons_of_mem p m),
      fun q m => sep.both q (List.mem_cons_of_mem p m),tail⟩
    simp only [List.map_cons,List.nodup_cons,r,c,and_true]
    constructor <;> intro h <;> obtain ⟨q,m,eq⟩ := List.mem_map.mp h
    · exact dist q m (!p.tipRow) (!q.tipRow) (by simp [endpoint,eq])
    · exact dist q m p.tipRow q.tipRow (by
        cases hp : p.tipRow <;> cases hq : q.tipRow <;> simp [endpoint,hp,hq,eq])

open Dictionary Cover Layers
variable {n r N j k : ℕ} {s v : UMP.Selection n}
    {B : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}
    {M : Vertex n r (N+1) → Vertex n r (N+1) → F}
    {qs : List (Pivot (Vertex n r (N+1)))}

theorem Log.coordinates (log : Log (Set.range (embed n r (N+1))) M t qs)
    (bi : Bipartite (setup s ∅ N).base t.A) (p) (m : p ∈ qs) :
    p.row ∈ required t s v ∧ p.col ∈ incoming t s v := by
  have sides := bi _ _ (diagonal_of_reverse log.built.reverse m)
  have stored : (tip p,bud p) ∈ t.dummy := by
    rw [log.stored]
    exact mem_pairs.mpr ⟨_,m,names_pair p⟩
  refine ⟨mem_filter.mpr ⟨mem_band.mpr (.inr ⟨_,stored,?_⟩),sides.1⟩,
    mem_filter.mpr ⟨mem_band.mpr (.inr ⟨_,stored,?_⟩),sides.2⟩⟩ <;>
    cases e : p.tipRow <;> simp [tip,bud,e]

open Dictionary Cover Layers
variable [DecidableEq F]

theorem hit_free_run (hs : Independent B s) (bound : 2*n ≤ N)
    (hit : (execute B s N k).1 = .hit t j x y)
    (log : Log (Set.range (embed n r (N+1))) M t qs)
    (del : Pivot (Vertex n r (N+1)) → Bool) :
    let v := project s t x y
    let ps := qs.filter del
    let R := required t s v \ (ps.map Pivot.row).toFinset
    let C := incoming t s v \ (ps.map Pivot.col).toFinset
    let A := Pivot.run t.A ps
    Independent B v ↔ Free (fun i l => A l i) C R ∧
      Free A (R ∪ (liveRoots t).image (unitRow n N)) C := by
  intro v ps R C A
  have rev := log.built.reverse.filtered del
  have sep : Separate (Set.range (embed n r (N+1))) ps :=
    ⟨fun p m => log.chain.separate.reserved p (List.mem_filter.mp m).1,
      fun p m => log.chain.separate.both p (List.mem_filter.mp m).1,
      log.chain.separate.apart.filter _⟩
  obtain ⟨rows,cols⟩ := sep.coordinates
  have inside (q) (m : q ∈ ps) : q.row ∈ required t s v ∧ q.col ∈ incoming t s v :=
    log.coordinates (outer_data hs bound hit).core.bi q (List.mem_filter.mp m).1
  let Z := (liveRoots t).image (unitRow n N)
  have more (q) (m : q ∈ ps) : q.row ∈ required t s v ∪ Z ∧ q.col ∈ incoming t s v :=
    ⟨mem_union_left _ (inside q m).1,(inside q m).2⟩
  have keep : (required t s v ∪ Z) \ (ps.map Pivot.row).toFinset = R ∪ Z := by
    rw [union_sdiff_distrib]
    congr 1
    apply sdiff_eq_self_of_disjoint
    apply disjoint_left.mpr
    intro z hz m
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    exact disjoint_left.mp log.band_disjoint (inside q mq).1 hz
  exact (hit_free hs bound hit).trans (and_congr (free_run_rows rev rows cols inside)
    ((free_run rev rows cols more).trans (by rw [keep])))

end UMP.HI.Reverse
