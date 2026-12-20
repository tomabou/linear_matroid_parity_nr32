import UMP.ShellLinkLift

/-! # Nested levels and a charged search on the way back down

A promotion enlarges the upper row, so all yet higher rows remain
nested. The potential counts both tree and non-tree records.
-/

namespace UMP.Connect.Tower
variable {V : Type} [DecidableEq V] [Fintype V] {N i : ℕ} {e a : Edge V}
    {L H M : State V} {t : List (State V)} {o : Option (Edge V)}

inductive Good (N : ℕ) : ℕ → State V → List (State V) → Prop where
  | top {i : ℕ} {L : State V} : Row N i L → N < 2^(i+1) → Good N i L []
  | step {i : ℕ} {L H : State V} {t : List (State V)} : Row N i L → Under L H → Good N (i+1) H t → Good N i L (H::t)

theorem Good.row (h : Good N i L t) : Row N i L := by
  cases h with
  | top h _ => exact h
  | step h _ _ => exact h

theorem Good.enlarge (h : Good N i H t) (r : Row N i L) (inc : Under L H) : Good N i L t := by
  cases h with
  | top _ b => exact .top r b
  | step _ g ht => exact .step r (inc.trans g) ht

theorem Row.higher (hl : Row N i L) (hh : Row N (i+1) H) (sub : Under L H)
    (he : e ∈ L.tree) (hne : e ∉ H.tree) :
    Row N (i+1) (descend L H e).high ∧ Under (descend L H e).high H := by
  have b := hl.layer hh sub
  have step := b.step he hne
  have lt : (descend L H e).low.edges.Nodup := by
    rw [b.drop_eq he hne]
    exact (hl.local_cut he).1.simple
  have ht : (descend L H e).high.tree.Nodup :=
    (hl.tree_nd.erase _).filter _
  have hs := higher_nodup (e := e) hl.spare_nd hh.spare_nd
  have hd := (List.nodup_append.mp lt).2.2
  refine ⟨⟨step.high,step.highSize,List.nodup_append.mpr ⟨ht,hs,?_⟩⟩,
    ⟨keep_higher (lower_subset sub.trees hne),List.subset_append_right ..⟩⟩
  intro a ha b hb
  exact hd _ (step.trees ha) _ (step.spares hb)

def weight (t : List (State V)) := (t.map fun z => z.edges.length).sum

omit [DecidableEq V] [Fintype V] in
theorem weight_cons (L : State V) (t : List (State V)) :
    weight (L::t) = L.edges.length + weight t := by simp [weight]

/-- Cost counts replacement inspections and the number of newly
promoted tree and spare edges. No fee here for constructing the lists. -/
def fee (L H : State V) (e : Edge V) :=
  let d := descend L H e
  d.inspected + (d.high.tree.length - H.tree.length) + (d.high.spare.length - H.spare.length)

theorem Row.fee_le (hh : Row N (i+1) H) (sub : Under L H) (hne : e ∉ H.tree) :
    fee L H e + 2*H.edges.length ≤ 2*(descend L H e).high.edges.length + 1 := by
  have ht : H.tree ⊆ (descend L H e).high.tree := keep_higher (lower_subset sub.trees hne)
  have hs : H.spare ⊆ (descend L H e).high.spare := List.subset_append_right ..
  have a := hh.tree_nd.length_le_of_subset ht
  have b := hh.spare_nd.length_le_of_subset hs
  have c := descend_cost L H e
  simp only [fee,State.edges,List.length_append]
  omega

structure Cut (V : Type) where
  low : State V
  tail : List (State V)
  found : Option (Edge V)
  cost : ℕ

def search (L H : State V) (t : List (State V)) (e : Edge V) : Cut V :=
  let d := descend L H e
  ⟨d.low,d.high::t,(scan (L.tree.erase e) e H L.spare).found,fee L H e⟩

structure CutOk (N i : ℕ) (L : State V) (t : List (State V)) (e : Edge V) (z : Cut V) : Prop where
  good : Good N i z.low z.tail
  len : z.tail.length = t.length
  cert : Cert L e z.found
  exactLow : z.low = install L e z.found
  bound : z.cost + 2*weight t ≤ 2*weight z.tail + 3*t.length

theorem search_spec (hl : Row N i L) (h : Good N (i+1) H t) (sub : Under L H)
    (he : e ∈ L.tree) (hne : e ∉ H.tree) :
    let z := search L H t e
    CutOk N i L (H::t) e z ∧ z.cost + 2*weight (H::t) ≤ 2*weight z.tail + 1 := by
  intro z
  have b := hl.layer h.row sub
  have step := b.step he hne
  obtain ⟨higher,inc⟩ := hl.higher h.row sub he hne
  have high := h.enlarge higher inc
  have out : (scan (L.tree.erase e) e H L.spare).found =
      crossing (L.tree.erase e) L.spare :=
    scan_found h.row.valid (lower_subset sub.trees hne)
      (fun _ hv => (hl.valid.spans _ hv).mono (List.perm_cons_erase he).subset)
  have lo := hl.local_cut he
  have exactBound : z.cost + 2*weight (H::t) ≤ 2*weight z.tail + 1 := by
    have := h.row.fee_le sub hne
    simp only [z,search,weight_cons]
    omega
  refine ⟨⟨.step ?_ ⟨step.trees,step.spares⟩ high,rfl,?_,?_,?_⟩,exactBound⟩
  · dsimp only [z,search]; rw [b.drop_eq he hne]
    exact lo.1
  · simp only [z,search,out]
    exact lo.2.1
  · simp only [z,search,out,b.drop_eq he hne]
    exact lo.2.2
  · rw [List.length_cons]
    omega

end UMP.Connect.Tower
