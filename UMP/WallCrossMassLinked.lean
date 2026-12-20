import UMP.WallCrossMassWitness

/-! # Batched witness lookup in a compressed transfer

The forest sources are distinct before copy expansion, irrespective of
the mark or the matrix entries.  Every lookup made after expansion still
uses a source-target pair of that same forest. -/
namespace UMP.Shell.Chain.Probe.Sweep.Fold
open TreeBasis TreeTransfer TreeTransfer.Twins Beta HubCut UMP.Restore
set_option synthInstance.maxSize 4096
variable {F K J : Type} [Field F] [DecidableEq F] [DecidableEq K] [DecidableEq J]
    [Hashable K] {m : ℕ}
    (ck : Position m → K) (rk : Position m → J)
    (B : Position m → Position m → F) (live : Position m → Bool)

def runLinked (rows : Idx rk → List (Idx ck)) (cols : Idx ck → List (Idx rk))
    (l : LayerEdges m) :=
  let s := tag ck
  let mask := live ∘ pick rk
  let b := label F mask
  let D := fun x => (cols x).filterMap (toLive F mask)
  let z := Planner.thin D (Twins.published s (input l))
  let e := z.state.es.map Prod.swap
  let extra := (positions m).filter fun u => decide (u ≠ pick rk (tag rk u))
  let o := Twins.run (group rk) mask extra (fun u x => B u (pick ck x)) b D e rows (keys rk)
  let index := linkedBack ck e l
  (z.pinnedPops+z.freePops,o.1,o.2.map index)

omit [DecidableEq F] in
private theorem expand_edges {P Q C : Type} [DecidableEq Q]
    (g : Groups P Q) (mask : Q → Bool) (extra : List P)
    {es : List (C × C)} {ls : List (Edge C Q)} {A : Q → C → F}
    (valid : ∀ e ∈ ls, Valid A es e) :
    ∀ e ∈ expand g mask extra ls, (e.x,e.y) ∈ es := by
  intro e me
  rcases List.mem_append.mp me with h|h
  · obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    exact (valid x m).1
  · obtain ⟨i,_,h⟩ := List.mem_filterMap.mp h
    obtain ⟨z,hz,eq⟩ := Option.map_eq_some_iff.mp h
    subst e
    exact (oriented_valid valid _ (sound hz).1).1

theorem runLinked_eq (l : LayerEdges m) :
    let A := table ck rk B
    runLinked ck rk B live (byRow A (keys ck))
      (fun x => (keys rk).filter fun y => decide (A y x ≠ 0)) l =
      Fold.run ck rk B live l := by
  intro A
  let s := tag ck
  let g := group rk
  let mask := live ∘ pick rk
  let b := label F mask
  let W := fun u x => B u (pick ck x)
  let D := byCol A mask (keys rk)
  let pub := Twins.published s (input l)
  let z := Planner.thin D pub
  let es := z.state.es.map Prod.swap
  let extra := (positions m).filter fun u => decide (u ≠ pick rk (tag rk u))
  let S := byRow A (keys ck)
  let out := Twins.run g mask extra W b D es S (keys rk)
  let X := Beta.restrict A id b
  have col : Supports X D := listed A mask _ (distinct_keys rk) (all_keys rk)
  have self : Preserves (fun i r => X r i) (tree pub) (tree pub) :=
    ⟨fun _ _ e => e,fun _ k => k,fun _ _ e => e⟩
  obtain ⟨cov,nd,_,_⟩ := thin_cover col (fun _ => Iff.rfl) self (fun _ _ e => Or.symm e)
  have unique : ∀ y, (S y).Nodup := fun _ => (distinct_keys ck).filter _
  have hit : ∀ y x, x ∈ S y ↔ A y x ≠ 0 := by
    intro y x
    simp only [S,byRow,List.mem_filter,all_keys,true_and,decide_eq_true_eq]
  obtain ⟨_,ha,hi,_⟩ := transfer_preserves col cov nd unique hit (keys rk)
    (fun i _ => all_keys rk i) (all_keys ck) []
  let res := transfer X D es A S (keys rk)
  have valid := res.traces_valid (M := A) (G := tree pub) ha (fun i n w m => (hi i n w m).2)
  have mem : ∀ e ∈ out.2, (e.x,e.y) ∈ es := expand_edges g mask extra valid
  have eq : out.2.map (linkedBack ck es l) = out.2.map (back ck l) := by
    exact List.map_congr_left fun e me => linkedBack_eq ck l nd (mem e me)
  exact congrArg (fun v => (z.pinnedPops+z.freePops,out.1,v)) eq

end UMP.Shell.Chain.Probe.Sweep.Fold
