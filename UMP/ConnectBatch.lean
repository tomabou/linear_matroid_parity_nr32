import UMP.ConnectRepair
import UMP.ConnectCount

/-!
# Charging replacement probes over a batch of cuts at one level

For a sequence of deletions at this level, including failed replacements,
each failed probe enters the next layer permanently. Hence the total
number of probes, including successful probes, is at most the number of
cuts plus the initial number of unused edges. This is a count of incident
probes only. It excludes generating incident lists and updating the trees.
-/

namespace UMP.Connect

variable {V : Type} [DecidableEq V] [Fintype V]
    {L H : State V} {e : Edge V} {N i : ℕ}

theorem higher_nodup (hl : L.spare.Nodup) (hh : H.spare.Nodup) :
    (descend L H e).high.spare.Nodup := by
  let U := L.tree.erase e
  let t := incident U (smaller U e) H L.spare
  change ((scan U e H L.spare).failed ++ H.spare).Nodup
  refine List.nodup_append.mpr ⟨(inspect_failed (label U) t).1.nodup (hl.filter _),hh,?_⟩
  intro a ha b hb he
  subst b
  exact (scan_failed ha).2.1 hb

theorem Layered.fewer (h : Layered N i L H) (he : e ∈ L.tree) (hn : e ∉ H.tree) :
    List.Sublist (descend L H e).low.spare L.spare := by
  rw [h.lower_eq he hn,repair]
  split
  · exact List.Sublist.refl _
  · exact List.erase_sublist

def batch (L H : State V) : List (Edge V) → Result V
  | [] => ⟨L,H,0⟩
  | e::t =>
    let z := descend L H e
    let r := batch z.low z.high t
    ⟨r.low,r.high,z.inspected+r.inspected⟩

/-- A batch at one level contains exactly requests for tree edges belonging
to that level and absent from the already processed higher layer. -/
def AtLevel (L H : State V) : List (Edge V) → Prop
  | [] => True
  | e::t => e ∈ L.tree ∧ e ∉ H.tree ∧ AtLevel (descend L H e).low (descend L H e).high t

variable {t : List (Edge V)}

theorem batch_charge (L H : State V) (t : List (Edge V)) :
    (batch L H t).inspected + H.spare.length ≤ (batch L H t).high.spare.length + t.length := by
  induction t generalizing L H with
  | nil => simp [batch]
  | cons e t ih =>
    have hc := descend_cost L H e
    have ht := ih (descend L H e).low (descend L H e).high
    dsimp only [batch,List.length_cons]
    omega

theorem Layered.batch_spec (h : Layered N i L H) (ht : AtLevel L H t)
    (hl : L.spare.Nodup) (hh : H.spare.Nodup) :
    let r := batch L H t
    Layered N i r.low r.high ∧ r.low = t.foldl drop L ∧
      r.low.spare ⊆ L.spare ∧ r.high.spare.Nodup := by
  induction t generalizing L H with
  | nil => exact ⟨h,rfl,List.Subset.refl _,hh⟩
  | cons e t ih =>
    obtain ⟨he,hn,ha⟩ := ht
    have hc := h.fewer he hn
    obtain ⟨hr,heq,hs,hd⟩ := ih (h.step he hn) ha (hc.nodup hl) (higher_nodup hl hh)
    dsimp only [batch,List.foldl_cons]
    exact ⟨hr,heq.trans (by rw [h.drop_eq he hn]),fun _ hm => hc.subset (hs hm),hd⟩

theorem Layered.batch_bound (h : Layered N i L H) (ht : AtLevel L H t)
    (hl : L.spare.Nodup) (hh : H.spare.Nodup) :
    (batch L H t).inspected + H.spare.length ≤ L.spare.length + t.length := by
  obtain ⟨hr,_,hs,hd⟩ := h.batch_spec ht hl hh
  have hm := hd.length_le_of_subset (show (batch L H t).high.spare ⊆ L.spare from
    fun _ hv => hs (hr.spares hv))
  exact (batch_charge L H t).trans (Nat.add_le_add_right hm _)

theorem base_layer (h : Valid L) (hn : 2 ≤ Fintype.card V) :
    Layered (Fintype.card V) 0 L (empty V) := by
  refine ⟨h,empty_valid,by simp [empty],by simp [empty],?_,?_⟩
  · intro x
    simpa using Finset.card_le_univ (part L.tree x)
  · intro x
    have he : part (empty V).tree x = {x} := by
      ext y
      simp [part,empty,label,eq_comm]
    rw [he,Finset.card_singleton]
    exact hn

theorem Correct.batch_bound {s : Index V} (h : Correct s) (hn : 2 ≤ Fintype.card V)
    (ht : AtLevel s.view (empty V) t) :
    (batch s.view (empty V) t).inspected ≤ s.view.spare.length + t.length := by
  have hd : s.view.edges.Nodup :=
    List.nodup_iff_count_le_one.mpr fun e => (h.represents e).trans_le (min_le_left _ _)
  exact (base_layer h.valid hn).batch_bound ht (List.nodup_append.mp hd).2.1 .nil

end UMP.Connect
