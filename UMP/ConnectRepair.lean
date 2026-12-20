import UMP.ConnectScan

/-!
# A certified pair of levels of the dynamic forest

The lower layer still holds the edge to be cut. At the next layer
the edge is absent. Inspect the current-level non-tree edges incident
to the smaller side. The output lower layer agrees exactly with an
unrestricted deterministic replacement search. The upper layer retains
its spanning and size invariants. All inspections except possibly one
are paid for by growth of the next level's non-tree list.
-/

namespace UMP.Connect
variable {V : Type} [DecidableEq V] {U B : List (Edge V)}
    {e v : Edge V} {L H : State V}

theorem retains_spare (hb : v ∈ B) (hr : Reach U v.1 v.2) :
    v ∈ (repair U B).spare := by
  unfold repair
  cases he : crossing U B with
  | none => exact hb
  | some a =>
    have hn : v ≠ a := by
      intro h
      subst a
      have hi := List.find?_some (p := fun b : Edge V =>
        decide (label U b.1 ≠ label U b.2)) he
      exact of_decide_eq_true hi (reach_iff.mp hr)
    exact (List.mem_erase_of_ne hn).mpr hb

theorem retains_tree : U ⊆ (repair U B).tree := by
  unfold repair
  cases crossing U B
  · exact List.Subset.refl _
  · exact List.subset_cons_of_subset _ (List.Subset.refl _)

variable [Fintype V] {N i : ℕ}

theorem Valid.drop_bound (h : Valid L) (hb : Bound N i L.tree) (e : Edge V) :
    Bound N i (Connect.drop L e).tree := by
  intro x
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) (hb x)
  intro y hy
  have hr := (h.drop e).reach.mpr (mem_part.mp hy)
  have hs : (Connect.drop L e).edges ⊆ L.edges :=
    fun _ hm => List.mem_of_mem_erase ((drop_edges L e).subset hm)
  exact mem_part.mpr (h.reach.mp (hr.mono hs))

structure Layered (N i : ℕ) (L H : State V) : Prop where
  low : Valid L
  high : Valid H
  trees : H.tree ⊆ L.tree
  spares : H.spare ⊆ L.spare
  lowSize : Bound N i L.tree
  highSize : Bound N (i+1) H.tree

structure Result (V : Type) where
  low : State V
  high : State V
  inspected : ℕ

def descend (L H : State V) (e : Edge V) : Result V :=
  let U := L.tree.erase e
  let r := smaller U e
  let z := scan U e H L.spare
  let low := match z.found with
    | none => ⟨U,L.spare⟩
    | some a => ⟨a::U,L.spare.erase a⟩
  ⟨low,promote U r H z.failed,z.cost⟩

theorem descend_cost (L H : State V) (e : Edge V) :
    (descend L H e).inspected + H.spare.length ≤ (descend L H e).high.spare.length + 1 := by
  let U := L.tree.erase e
  let t := incident U (smaller U e) H L.spare
  have hc := inspect_cost (label U) t
  dsimp only at hc
  change (inspect (label U) t).cost + H.spare.length ≤
    ((inspect (label U) t).failed ++ H.spare).length + 1
  rw [List.length_append,hc]
  split <;> omega

omit [Fintype V] in
theorem lower_subset (ht : H.tree ⊆ L.tree) (hn : e ∉ H.tree) :
    H.tree ⊆ L.tree.erase e := by
  intro v hv
  have he : v ≠ e := by rintro rfl; contradiction
  exact (List.mem_erase_of_ne he).mpr (ht hv)

theorem Layered.lower_eq (h : Layered N i L H) (he : e ∈ L.tree) (hn : e ∉ H.tree) :
    (descend L H e).low = repair (L.tree.erase e) L.spare := by
  have hs (v : Edge V) (hv : v ∈ L.spare) :=
    (h.low.spans _ hv).mono (List.perm_cons_erase he).subset
  dsimp only [descend]
  rw [scan_found h.high (lower_subset h.trees hn) hs]
  rfl

theorem Layered.drop_eq (h : Layered N i L H) (he : e ∈ L.tree) (hn : e ∉ H.tree) :
    (descend L H e).low = drop L e := by
  rw [h.lower_eq he hn,drop,ite_eq_left he]

theorem Layered.step (h : Layered N i L H) (he : e ∈ L.tree) (hn : e ∉ H.tree) :
    Layered N i (descend L H e).low (descend L H e).high := by
  let U := L.tree.erase e
  have ht : H.tree ⊆ U := lower_subset h.trees hn
  have hu : Forest U := h.low.acyclic.erase e
  have hs := h.low.acyclic.cut_half he h.lowSize
  constructor
  · rw [h.drop_eq he hn]
    exact h.low.drop e
  · exact promote_valid hu h.high ht (fun _ hv => (scan_failed hv).2.2)
  · rw [h.lower_eq he hn]
    exact fun _ hv => retains_tree (promote_sub _ _ _ _ hv)
  · rw [h.lower_eq he hn]
    intro v hv
    change v ∈ (scan U e H L.spare).failed ++ H.spare at hv
    rcases List.mem_append.mp hv with hf|hh
    · obtain ⟨hb,_,ha,hc⟩ := scan_failed hf
      exact retains_spare hb ((mem_part.mp ha).symm.trans (mem_part.mp hc))
    · exact retains_spare (h.spares hh) ((h.high.spans _ hh).mono ht)
  · rw [h.drop_eq he hn]
    exact h.low.drop_bound h.lowSize e
  · exact promote_bound h.highSize hs

end UMP.Connect
