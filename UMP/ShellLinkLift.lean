import UMP.ConnectBatch

/-! # Propagating a replacement across lower forests (§5.6)

A successful search at a higher level must install the *same* edge
at all lower levels. An independent first-crossing search need not
preserve nesting. We certify the replacement by the path it restores.
-/

namespace UMP.Connect.Tower
variable {V : Type} [DecidableEq V] [Fintype V] {L H M : State V}
    {N i : ℕ} {e a : Edge V} {o : Option (Edge V)}

structure Row (N i : ℕ) (L : State V) : Prop where
  valid : Valid L
  size : Bound N i L.tree
  simple : L.edges.Nodup

structure Under (L H : State V) : Prop where
  trees : H.tree ⊆ L.tree
  spares : H.spare ⊆ L.spare

omit [DecidableEq V] [Fintype V] in
theorem Under.trans (h : Under L H) (g : Under H M) : Under L M :=
  ⟨fun _ hv => h.trees (g.trees hv),fun _ hv => h.spares (g.spares hv)⟩

omit [DecidableEq V] [Fintype V] in
theorem Under.edges (h : Under L H) : H.edges ⊆ L.edges := by
  intro v hv
  exact List.mem_append.mpr ((List.mem_append.mp hv).imp (@h.trees _) (@h.spares _))

theorem Row.layer (hl : Row N i L) (hh : Row N (i+1) H) (h : Under L H) : Layered N i L H :=
  ⟨hl.valid,hh.valid,h.trees,h.spares,hl.size,hh.size⟩

theorem Row.no_cut (h : Row N i L) (top : N < 2^(i+1)) : e ∉ L.tree := by
  intro he
  have b := h.valid.acyclic.cut_half he h.size
  exact top.not_ge ((Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr ⟨_,mem_own _ _⟩)).trans b)

omit [Fintype V] in
theorem erase_sub {U W : List (Edge V)} (h : U ⊆ W) (e : Edge V) (nd : U.Nodup) :
    U.erase e ⊆ W.erase e := by
  intro v hv
  have hn : v ≠ e := by rintro rfl; exact nd.not_mem_erase hv
  exact (List.mem_erase_of_ne hn).mpr (h (List.mem_of_mem_erase hv))

def install (L : State V) (e : Edge V) : Option (Edge V) → State V
  | none => ⟨L.tree.erase e,L.spare⟩
  | some a => ⟨a::L.tree.erase e,L.spare.erase a⟩

/-- No edge selected, or an unused edge restoring the endpoints of the cut. -/
def Cert (L : State V) (e : Edge V) : Option (Edge V) → Prop
  | none => True
  | some a => a ∈ L.spare ∧ Reach (a::L.tree.erase e) e.1 e.2

theorem Row.tree_nd (h : Row N i L) : L.tree.Nodup := (List.nodup_append.mp h.simple).1

theorem Row.spare_nd (h : Row N i L) : L.spare.Nodup := (List.nodup_append.mp h.simple).2.1

theorem Row.cert_up (hh : Row N (i+1) H) (h : Under L H)
    (c : Cert H e (some a)) : Cert L e (some a) := by
  obtain ⟨ha,hr⟩ := c
  exact ⟨h.spares ha,hr.mono (List.cons_subset_cons _ (erase_sub h.trees e hh.tree_nd))⟩

theorem Row.lifted (hh : Row N (i+1) H) (h : Under L H) (e a : Edge V) :
    Under (install L e (some a)) (install H e (some a)) :=
  ⟨List.cons_subset_cons _ (erase_sub h.trees e hh.tree_nd),erase_sub h.spares a hh.spare_nd⟩

omit [Fintype V] in
theorem install_edges (he : e ∈ L.tree) (c : Cert L e o) :
    (install L e o).edges.Perm (L.edges.erase e) := by
  unfold State.edges
  rw [List.erase_append_left _ he]
  cases o with
  | none => exact List.Perm.refl _
  | some a =>
    have ha := (show a ∈ L.spare ∧ _ from c).1
    exact List.perm_middle.symm.trans ((List.perm_cons_erase ha).symm.append_left _)

theorem Row.installed (hl : Row N i L) (he : e ∈ L.tree) (c : Cert L e (some a)) :
    Row N i (install L e (some a)) := by
  have hp := install_edges he c
  obtain ⟨_,hr⟩ := c
  have ok : Valid (install L e (some a)) := by
    constructor
    · apply Forest.join (hl.valid.acyclic.erase e)
      intro ha
      exact hl.valid.acyclic.bridge he (hr.reinsert ha (List.Subset.refl _))
    · intro v hv
      have hv' : v ∈ L.spare := List.mem_of_mem_erase hv
      exact ((hl.valid.spans _ hv').mono (List.perm_cons_erase he).subset).reinsert hr
        (List.subset_cons_of_subset _ (List.Subset.refl _))
  refine ⟨ok,?_,hp.nodup_iff.mpr (hl.simple.erase _)⟩
  intro x
  refine (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)).trans (hl.size x)
  intro y hy
  apply mem_part.mpr
  apply hl.valid.reach.mp
  exact (ok.reach.mpr (mem_part.mp hy)).mono (fun _ hv => List.mem_of_mem_erase (hp.subset hv))

theorem Row.local_cut (hl : Row N i L) (he : e ∈ L.tree) :
    Row N i (drop L e) ∧ Cert L e (crossing (L.tree.erase e) L.spare) ∧
      drop L e = install L e (crossing (L.tree.erase e) L.spare) := by
  refine ⟨⟨hl.valid.drop _,hl.valid.drop_bound hl.size _,
    (drop_edges L e).nodup_iff.mpr (hl.simple.erase _)⟩,?_⟩
  rw [drop,ite_eq_left he,repair]
  cases h : crossing (L.tree.erase e) L.spare with
  | none => exact ⟨trivial,rfl⟩
  | some a =>
    have ha := List.mem_of_find?_eq_some h
    have hn : ¬ Reach (L.tree.erase e) a.1 a.2 :=
      mt reach_iff.mp (of_decide_eq_true (List.find?_some (p := fun v : Edge V =>
        decide (label (L.tree.erase e) v.1 ≠ label (L.tree.erase e) v.2)) h))
    exact ⟨⟨ha,exchange (e := e) (v := a)
      ((hl.valid.spans _ ha).mono (List.perm_cons_erase he).subset) hn⟩,rfl⟩

end UMP.Connect.Tower
