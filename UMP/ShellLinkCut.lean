import UMP.ShellLinkStack

/-! # All-level tree and non-tree deletion -/

namespace UMP.Connect.Tower
variable {V : Type} [DecidableEq V] [Fintype V] {N i : ℕ} {e a : Edge V}
    {L H M : State V} {t : List (State V)} {o : Option (Edge V)}

/-- First repair the highest affected row. A higher successful probe
suppresses lower searches, but its replacement is installed there too. -/
def relay (L : State V) (e : Edge V) (z : Cut V) : Cut V :=
  match z.found with
  | some a => ⟨install L e (some a),z.low::z.tail,some a,z.cost⟩
  | none =>
    let r := search L z.low z.tail e
    {r with cost := r.cost + z.cost}

def cut (L : State V) (e : Edge V) : List (State V) → Cut V
  | [] => ⟨L,[],none,0⟩
  | H::t => if e ∈ H.tree then relay L e (cut H e t) else search L H t e

theorem relay_spec (hl : Row N i L) (hh : Row N (i+1) H) (sub : Under L H)
    (he : e ∈ H.tree) {z : Cut V} (c : CutOk N (i+1) H t e z) :
    CutOk N i L (H::t) e (relay L e z) := by
  have le : e ∈ L.tree := sub.trees he
  have sz := c.len
  have recCost := c.bound
  have eq := c.exactLow
  have perm : z.low.edges.Perm (H.edges.erase e) := by
    rw [eq]
    exact install_edges he c.cert
  have len : z.low.edges.length + 1 = H.edges.length := by
    rw [perm.length_eq]
    exact (List.perm_cons_erase
      (show e ∈ H.edges from List.mem_append.mpr (.inl he))).length_eq.symm
  unfold relay
  cases h : z.found with
  | some a =>
    have ck := c.cert
    rw [h] at ck eq
    have cert := hh.cert_up sub ck
    have nesting := hh.lifted sub e a
    rw [← eq] at nesting
    refine ⟨.step (hl.installed le cert) nesting c.good,
      by simp [sz],cert,rfl,?_⟩
    simp only [weight_cons,List.length_cons]
    omega
  | none =>
    rw [h] at eq
    have below : Under L z.low := by
      rw [eq]
      exact ⟨fun _ hv => sub.trees (List.mem_of_mem_erase hv),sub.spares⟩
    have no : e ∉ z.low.tree := by
      rw [eq]
      exact hh.tree_nd.not_mem_erase
    obtain ⟨b,feeBound⟩ := search_spec hl c.good below le no
    refine ⟨b.good,b.len.trans (by simp [sz]),
      b.cert,b.exactLow,?_⟩
    change (search L z.low z.tail e).cost + z.cost + 2*weight (H :: t) ≤
      2*weight (search L z.low z.tail e).tail + 3*(H :: t).length
    rw [weight_cons] at feeBound ⊢
    rw [List.length_cons]
    omega

theorem cut_spec (h : Good N i L t) (he : e ∈ L.tree) :
    CutOk N i L t e (cut L e t) := by
  induction h with
  | top hl ht => exact (hl.no_cut ht he).elim
  | @step i L H t hl sub hh ih =>
    rw [cut]
    split
    · next yes => exact relay_spec hl hh.row sub yes (ih yes)
    · next no => exact (search_spec hl hh sub he no).1

/-- If the edge is not in the lowest forest, no forest changes.
Prune it from every spare list. This handles absent edges too. -/
def thin (e : Edge V) (L : State V) : State V := ⟨L.tree,L.spare.erase e⟩

theorem Row.thin_ok (hl : Row N i L) (e : Edge V) : Row N i (thin e L) := by
  refine ⟨⟨hl.valid.acyclic,fun _ hv => hl.valid.spans _ (List.mem_of_mem_erase hv)⟩,hl.size,?_⟩
  have h : List.Sublist (thin e L).edges L.edges := List.Sublist.append (List.Sublist.refl _) List.erase_sublist
  exact h.nodup hl.simple

theorem Good.thin_ok (h : Good N i L t) (e : Edge V) :
    Good N i (thin e L) (t.map (thin e)) := by
  induction h with
  | top hl ht => exact .top (hl.thin_ok _) ht
  | step hl sub hh ih =>
    exact .step (hl.thin_ok _) ⟨sub.trees,erase_sub sub.spares _ hh.row.spare_nd⟩ ih

omit [Fintype V] in
theorem thin_cost (t : List (State V)) (e : Edge V) :
    weight t ≤ weight (t.map (thin e)) + t.length := by
  induction t with
  | nil => simp
  | cons H t ih =>
    simp only [weight_cons,List.map_cons,List.length_cons]
    have len : H.edges.length ≤ (thin e H).edges.length + 1 := by
      simp only [State.edges,thin,List.length_append]
      by_cases h : e ∈ H.spare
      · have := (List.perm_cons_erase h).length_eq
        rw [List.length_cons] at this
        omega
      · rw [List.erase_of_not_mem h]
        omega
    omega

def remove (L : State V) (t : List (State V)) (e : Edge V) : Cut V :=
  if e ∈ L.tree then cut L e t else ⟨thin e L,t.map (thin e),none,0⟩

theorem remove_spec (h : Good N i L t) (e : Edge V) :
    let z := remove L t e
    Good N i z.low z.tail ∧ z.tail.length = t.length ∧ z.low.edges.Perm (L.edges.erase e) ∧
      z.cost + 2*weight t ≤ 2*weight z.tail + 3*t.length := by
  unfold remove
  split
  · next he =>
    have c := cut_spec h he
    exact ⟨c.good,c.len,by rw [c.exactLow]; exact install_edges he c.cert,c.bound⟩
  · next he =>
    refine ⟨h.thin_ok _,List.length_map _,?_,?_⟩
    · simp only [State.edges,thin,List.erase_append_right _ he]
      exact List.Perm.refl _
    · have := thin_cost t e
      dsimp only
      omega

end UMP.Connect.Tower
