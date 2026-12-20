import UMP.HICutContractRun
import UMP.HIPhaseLinkLevel

/-! # Simultaneous contraction on the actual frozen hit, and comparison with the
table after eliminating the auxiliary pairs. -/

namespace UMP.Shell.Contact.Gate
open Finset
variable {V : Type} [DecidableEq V]

/-- The same order of positive cuts can be used for any support. -/
noncomputable def postorder (C : Finset (Finset V)) :=
  C.toList.mergeSort fun H K => decide (H.card ≤ K.card)

omit [DecidableEq V] in
theorem schedule {C : Finset (Finset V)}
    (lam : ∀ H ∈ C, ∀ K ∈ C, ∀ x ∈ H, x ∈ K → H ⊆ K ∨ K ⊆ H)
    {P : Gate V → Prop} (ok : ∀ H ∈ C, ∃ g : Gate V, g.H = H ∧ P g) :
    ∃ l : List (Gate V), l.map Gate.H = postorder C ∧
      l.Pairwise Before ∧ ∀ g ∈ l, P g := by
  classical
  have all : ∀ H, ∃ g : Gate V, g.H = H ∧ (H ∈ C → P g) := by
    intro H
    by_cases m : H ∈ C
    · obtain ⟨g,e,p⟩ := ok H m
      exact ⟨g,e,fun _ => p⟩
    exact ⟨⟨H,false,fun _ => false⟩,rfl,fun h => (m h).elim⟩
  choose f hf using all
  have sorted : (postorder C).Pairwise (fun H K => decide (H.card ≤ K.card) = true) := by
    apply List.pairwise_mergeSort
    · simp only [decide_eq_true_eq]
      exact fun _ _ _ => Nat.le_trans
    · simp only [Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => le_total _ _
  have m {H} : H ∈ postorder C → H ∈ C := by simp [postorder]
  refine ⟨(postorder C).map f,?_,?_,?_⟩
  · have e : Gate.H ∘ f = id := funext fun H => (hf H).1
    simp [List.map_map,e]
  · rw [List.pairwise_map]
    refine sorted.imp_of_mem fun {H K} h k le => ?_
    rw [Before,(hf H).1,(hf K).1]
    by_cases d : Disjoint H K
    · exact .inl d
    obtain ⟨x,hx,kx⟩ := not_disjoint_iff.mp d
    rcases lam H (m h) K (m k) x hx kx with sub|sub
    · exact .inr sub
    exact .inr (eq_of_subset_of_card_le sub (of_decide_eq_true le)).ge
  · intro g hg
    obtain ⟨H,h,rfl⟩ := List.mem_map.mp hg
    exact (hf H).2 (m h)

end UMP.Shell.Contact.Gate

namespace UMP.HI.PhaseLink
open Dictionary Config Cover Layers Finset Frozen Augment Peel Reverse Bulk Opening
open UMP.Shell.Contact
variable {F : Type} [Field F] [DecidableEq F] {n r N j k a : ℕ}
    {s v : UMP.Selection n} {D : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}
    {I : Type} [Fintype I] [DecidableEq I]
    {L : Frozen.Selection (Node n r N) I} {B : Support (Node n r N)}

/-- Admission is read at the original endpoint, at the prescribed height of its
own cut. It is not re-evaluated on the padding row of an already processed child. -/
def Scheduled (A : PairMatrix F r n) (s : UMP.Selection n) (t : State (Node n r N) F)
    (j : ℕ) (L : Frozen.Selection (Node n r N) I) (B : Support (Node n r N))
    (l : List (Gate (Node n r N))) : Prop :=
  let c := setup s (Blocks.active A s) N
  l.map Gate.H = Gate.postorder (c.frozen t j).positivePart.cuts ∧
    l.Pairwise Gate.Before ∧ ∀ g ∈ l, ∃ p ∈ t.dummy, p.1 ∈ g.H ∧ p.2 ∉ g.H ∧
      g.b = decide (Chart.excess c.base L.vertices g.H = 1) ∧
      (∀ z, g.eligible z = true ↔ t.labeled z = true ∧
        c.height t z = c.height t p.1 + (interior g.H B.real).card) ∧
      g.Valid L.row L.col (L.minor t.A)

theorem Frame.schedule (f : Frame A s v D t j a L B)
    (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    ∃ l, Scheduled A s t j L B l := by
  let c := setup s (Blocks.active A s) N
  let P := (c.frozen t j).positivePart
  have lam : P.Laminar := fun H h K g =>
    (hit_full hs bound hit).1.laminar H (mem_filter.mp h).1 K (mem_filter.mp g).1
  unfold Scheduled
  apply Gate.schedule lam
  intro H h
  obtain ⟨p,m,pin,pout,ex,_⟩ := f.shells hs bound hit H h
  let b := decide (Chart.excess c.base L.vertices H = 1)
  let good := fun z => t.labeled z = true ∧
    c.height t z = c.height t p.1 + (interior H B.real).card
  let g : Gate (Node n r N) := ⟨H,b,fun z => decide (good z)⟩
  refine ⟨g,rfl,p,m,pin,pout,rfl,fun z => by simp [g,good,c],?_⟩
  · unfold Gate.Valid
    have e : offered g.H (UMP.Shell.Contact.axis g.b L.row L.col) (fun z => g.eligible z = true)
        = offered H (UMP.Shell.Contact.axis b L.row L.col) good := by
      ext i
      simp [offered,g]
    rw [e]
    exact ex

theorem Scheduled.det {l : List (Gate (Node n r N))} (h : Scheduled A s t j L B l) :
    Gate.contract l L.row L.col (L.minor t.A) = (L.minor t.A).det := by
  apply Gate.contract_eq h.2.1
  intro g m
  obtain ⟨_,_,_,_,_,_,e⟩ := h.2.2 g m
  exact e

theorem Scheduled.normalized {l : List (Gate (Node n r N))} (h : Scheduled A s t j L B l)
    (f : Frame A s v D t j a L B)
    (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    Gate.contract l L.row L.col (L.minor t.A) ≠ 0 ↔
      Free (chartAt A s N) (ends r N (s \ v) ∪ D.image (unitRow n N)) (ends r N (v \ s)) := by
  obtain ⟨_,log⟩ := hit_log hs bound hit
  obtain ⟨rows,cols⟩ := split_band f.vertex f.rows f.cols
  rw [h.det,← free_minor,rows,cols]
  exact log.unpivot_test (s := s) (outer_data hs bound hit).core.bi _ _

end UMP.HI.PhaseLink
