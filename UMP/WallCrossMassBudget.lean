import UMP.WallCrossMassLinked

/-! # Witness indexing cost on the recorded compressed pages

Count dictionary requests, index initialization, tests and indexed cell
accesses. These are event counts, with no claim of a deterministic RAM
implementation of the dictionary. -/
namespace UMP.Shell.Chain.Probe.Sweep.Fold
open TreeBasis TreeTransfer TreeTransfer.Twins Beta HubCut UMP.Restore
set_option synthInstance.maxSize 4096
variable {m : ℕ}

/-- Each adjacent pair of pages charges once for its witness index. -/
def linkBudget : Pages m → ℕ
  | [] => 0
  | [_] => 0
  | x::y::ys => 4*(2*m+2) + 15*y.1.length + 2*x.1.length + linkBudget (y :: ys)

private theorem linkBudget_pages (pages : Pages m) :
    linkBudget pages + 15 * (current pages).length ≤
      4*(pages.length-1)*(2*m+2) + 17*size pages := by
  induction pages with
  | nil => simp [current,size,linkBudget]
  | cons x ys ih =>
    cases ys with
    | nil => simp [linkBudget,size,current]; omega
    | cons y ys =>
      rw [linkBudget]
      have e : size (x::y::ys) = x.1.length+x.2.length+size (y::ys) := rfl
      rw [e]
      simp only [List.length_cons,Nat.add_sub_cancel,current,List.headD_cons] at ih ⊢
      rw [Nat.mul_add 4 ys.length 1,Nat.mul_one,Nat.add_mul]
      omega

theorem linkBudget_le (seed : LayerEdges m) (next : Next m) (l : ℕ) :
    linkBudget (record seed next l) ≤ 4*l*(2*m+2) + 17 * size (record seed next l) := by
  have len : (record seed next l).length = l+1 := by
    induction l with
    | zero => rfl
    | succ l ih => simp only [record,List.length_cons,ih]
  have k := linkBudget_pages (record seed next l)
  rw [len,Nat.add_sub_cancel] at k
  exact (Nat.le_add_right _ _).trans k

variable {F K J : Type} [Field F] [DecidableEq F] [DecidableEq K] [DecidableEq J]
    [Hashable K] (ck : Position m → K) (rk : Position m → J)
    (B : Position m → Position m → F) (live : Position m → Bool)

/-- Two requests per representative to build the first-copy map,
two arrays, three accesses per parent edge, a projection test per
input edge, up to four accesses per oriented candidate, and two
accesses per restored output edge. -/
def linkBill (l : LayerEdges m) (es : List (Idx ck × Idx ck)) (out : LayerEdges m) :=
  2*(positions m).length + 2*(2*m+2) + 3*es.length + l.length +
    4*(oriented (Twins.project (tag ck) (input l))).length + 2*out.length

private theorem forest_length {C : Type} (pub es : List (C × C))
    (nd : (es.map Prod.fst).Nodup) (src : ∀ x y, (x,y) ∈ es → tree pub x y) :
    es.length ≤ 2 * pub.length := by
  have sub : es ⊆ pub ++ pub.map Prod.swap := by
    rintro ⟨x,y⟩ me
    rcases src x y me with a|a
    · exact List.mem_append_left _ a
    · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.swap) a)
  have bound := (List.Nodup.of_map Prod.fst nd).length_le_of_subset sub
  simpa only [List.length_append,List.length_map,two_mul] using bound

theorem linkBill_le (l : LayerEdges m) :
    let A := table ck rk B
    let D := byCol A (live ∘ pick rk) (keys rk)
    let pub := Twins.published (tag ck) (input l)
    let es := (Planner.thin D pub).state.es.map Prod.swap
    let z := runLinked ck rk B live (byRow A (keys ck))
      (fun x => (keys rk).filter fun y => decide (A y x ≠ 0)) l
    let out := Twins.pairs z.2.2
    linkBill ck l es out ≤ 4*(2*m+2) + 15*l.length + 2*out.length := by
  intro A D pub es z out
  let X := Beta.restrict A id (label F (live ∘ pick rk))
  have col : Supports X D := listed A _ _ (distinct_keys rk) (all_keys rk)
  have self : Preserves (fun i r => X r i) (tree pub) (tree pub) :=
    ⟨fun _ _ e => e,fun _ k => k,fun _ _ e => e⟩
  obtain ⟨_,nd,src,_⟩ := thin_cover col (fun _ => Iff.rfl) self (fun _ _ e => Or.symm e)
  have forest := forest_length pub es nd src
  have small : pub.length ≤ l.length := (Twins.published_length _ _).trans
    (by simp only [input,List.length_map,le_refl])
  have same : (Twins.project (tag ck) (input l)).length = pub.length :=
    by simp only [pub,Twins.published,List.length_map]
  have np : (positions m).length = 2*m+2 := by simp [positions]; omega
  rw [linkBill,np,oriented_length,same]
  omega

end UMP.Shell.Chain.Probe.Sweep.Fold
