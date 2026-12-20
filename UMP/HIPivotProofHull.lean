import UMP.HIPivotProofHit

/-! # Minimal closure through contacts of auxiliary tips

The log lists new pairs first. One pass starting at the oldest pair suffices:
the tip of an older pair never meets an endpoint of a later insertion.
An omitted pair need not belong to a different final block. -/

namespace UMP.HI.Reverse
open Frozen Config Finset Peel
variable {V F : Type} [Field F] [DecidableEq V] [DecidableEq F]
    {A : V → V → F} {base : V → Bool} {D U : Finset V} {ps : List (Pivot V)}
    {p q : Pivot V} {O : Set V}

def hull (A : V → V → F) (D : Finset V) : List (Pivot V) → Finset V
  | [] => D
  | p :: ps =>
    let H := hull A D ps
    if ∃ z ∈ H, edge A (tip p) z then insert p.row (insert p.col H) else H

def Stable (A : V → V → F) (ps : List (Pivot V)) (U : Finset V) :=
  ∀ p ∈ ps, ∀ z ∈ U, Adj A (tip p) z → p.row ∈ U ∧ p.col ∈ U

theorem hull_least (incl : D ⊆ U) (h : Stable A ps U) : hull A D ps ⊆ U := by
  induction ps with
  | nil => exact incl
  | cons p ps ih =>
    have sub := ih fun q m => h q (List.mem_cons_of_mem _ m)
    rw [hull]
    split
    · next has =>
      obtain ⟨z,m,e⟩ := has
      obtain ⟨r,c⟩ := h p List.mem_cons_self z (sub m) (edge_iff.mp e)
      exact insert_subset r (insert_subset c sub)
    · exact sub

theorem hull_spec (bi : Bipartite base A) (rev : Pivot.Reverse A ps) (D : Finset V) :
    let H := hull A D ps
    D ⊆ H ∧ Stable A ps H ∧
    ∀ z ∈ H, z ∈ D ∨ ∃ p ∈ ps, p.row ∈ H ∧ p.col ∈ H ∧ (z = p.row ∨ z = p.col) := by
  induction ps with
  | nil => simp [hull,Stable]
  | cons p ps ih =>
    obtain ⟨incl,ok,orig⟩ := ih rev.2.2
    let H := hull A D ps
    have sub : H ⊆ hull A D (p :: ps) := by
      rw [hull]
      split
      · exact fun _ m => mem_insert_of_mem (mem_insert_of_mem m)
      · exact Subset.rfl
    have old (z) (m : z ∈ H) : z ∈ D ∨ ∃ q ∈ p :: ps,
        q.row ∈ hull A D (p :: ps) ∧ q.col ∈ hull A D (p :: ps) ∧ (z = q.row ∨ z = q.col) := by
      rcases orig z m with a|⟨q,mq,r,c,e⟩
      · exact .inl a
      · exact .inr ⟨q,List.mem_cons_of_mem _ mq,sub r,sub c,e⟩
    refine ⟨Subset.trans incl sub,?_,?_⟩
    · intro q mq z mz adj
      rcases List.mem_cons.mp mq with rfl|mq
      · rw [hull] at mz ⊢
        split
        · simp
        · next none =>
          rw [ite_eq_right none] at mz
          exact (none ⟨z,mz,edge_iff.mpr adj⟩).elim
      have no := avoids_endpoints bi rev.1 (diagonal_of_reverse rev.2.2 mq) (rev.2.1 _ mq)
      have back : z ∈ H := by
        rw [hull] at mz
        split at mz
        · rw [mem_insert,mem_insert] at mz
          have out : z ≠ tip p ∧ z ≠ bud p :=
            ⟨fun e => no.1 (e ▸ adj),fun e => no.2 (e ▸ adj)⟩
          cases b : p.tipRow <;> simp [tip,bud,b] at out
            <;> exact (mz.resolve_left (by tauto)).resolve_left (by tauto)
        · exact mz
      obtain ⟨r,c⟩ := ok q mq z back adj
      exact ⟨sub r,sub c⟩
    · intro z mz
      by_cases m : z ∈ H
      · exact old _ m
      right
      refine ⟨p,List.mem_cons_self,?_⟩
      rw [hull] at mz ⊢
      split at mz
      · next e =>
        rw [ite_eq_left e]
        simp only [mem_insert] at mz
        exact ⟨mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _),
          mz.imp_right fun l => l.resolve_right m⟩
      · exact (m mz).elim

omit [DecidableEq V] in
theorem Separate.unique (h : Separate O ps) (hp : p ∈ ps) (hq : q ∈ ps)
    {a b : Bool} (eq : endpoint p a = endpoint q b) : p = q := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hq
  rw [(h.inj eq).1]

omit [DecidableEq V] in
theorem Separate.unique_coord (h : Separate O ps) (hp : p ∈ ps) (hq : q ∈ ps)
    {z : V} (a : z = p.row ∨ z = p.col) (b : z = q.row ∨ z = q.col) : p = q := by
  have e (r : Pivot V) (m : z = r.row ∨ z = r.col) : ∃ a, endpoint r a = z := by
    rcases m with m|m
    · exact ⟨!r.tipRow,by simp [endpoint,m]⟩
    · exact ⟨r.tipRow,by cases b : r.tipRow <;> simp [endpoint,b,m]⟩
  obtain ⟨i,hi⟩ := e p a
  obtain ⟨j,hj⟩ := e q b
  exact h.unique hp hq (hi.trans hj.symm)

theorem Separate.hull_pair (sep : Separate O ps) (bi : Bipartite base A)
    (rev : Pivot.Reverse A ps) (sub : ↑D ⊆ O) (hp : p ∈ ps) :
    p.row ∈ hull A D ps ↔ p.col ∈ hull A D ps := by
  have both (z) (m : z ∈ hull A D ps) (e : z = p.row ∨ z = p.col) :
      p.row ∈ hull A D ps ∧ p.col ∈ hull A D ps := by
    rcases (hull_spec bi rev D).2.2 _ m with a|⟨q,hq,r,c,b⟩
    · have mem : z ∈ O := sub a
      rcases e with rfl|rfl
      · exact (sep.reserved p hp (!p.tipRow) (by simpa [endpoint] using mem)).elim
      · exact (sep.reserved p hp p.tipRow
          (by cases v : p.tipRow <;> simpa [endpoint,v] using mem)).elim
    · cases sep.unique_coord hp hq e b
      exact ⟨r,c⟩
  exact ⟨fun h => (both _ h (.inl rfl)).2,fun h => (both _ h (.inr rfl)).1⟩

end UMP.HI.Reverse
