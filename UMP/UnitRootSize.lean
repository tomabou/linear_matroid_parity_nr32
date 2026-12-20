import UMP.UnitRootRead
import UMP.CostCursorBand

/-! # Number of materialized records, panel work and private central queries -/
namespace UMP.UnitRoot
open UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}
open HI.Face.Stair HI.Face.Stair.Layout
variable {o : WallOutput s Z t j} {g b : ShellGroup s Z t j} {u : ↥(maxima s Z t j)}
open Stream.Bands
variable {z : Token n r N}
open Root.UnitStep Root.UnitStep.Stack
open scoped symmDiff
variable [DecidableEq F] {U : Book n r N}

section Width
variable {I W : Type} [Fintype I] [DecidableEq I] {L tip : I → ℕ} {m : Menu I n}
    {g : Fin n → I} {x : I → UMP.Selection n → W → F}

omit [DecidableEq F] in
theorem item_bound (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i)) :
    Fintype.card (Layout.Index L m) ≤ 5*n := by
  have bp := (paid_bound P).2
  have bq := (paid_bound Q).2
  rw [card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin] at bq
  have sub : (fun p : Layout.Index L m => ¬paid tip p) ≤ paid (fun i => 1-tip i) := by
    intro p h
    have := (P p.1).bt
    unfold paid at *
    dsimp
    omega
  have f := (Fintype.card_subtype_mono _ _ sub).trans bq
  rw [Fintype.card_subtype_compl] at f
  have : s.card ≤ n := by simpa using card_le_univ s
  unfold Paid at bp
  omega

end Width

theorem physical_sizes {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (ad : Admissible A) (w : o.Local (ds.map Step2.pivot)) :
    Fintype.card (Item o) ≤ 5*n ∧ Tower.bill (Levels o) (j+1) ≤ 324*(2*n)*r ∧
    (result o (ds.map Step2.pivot)).visits ≤ 324*(2*n)*r := by
  let c := scheduleLog_contacts h good big hit
  have levels := schedule_levels h good big (scheduleLog_hit hit).1
  let m := o.lists (cutoff c)
  have bases := w.bases c levels
  have reps := w.rays c
  let sites := bud_sites_general h good big hit m
  have cap (i) : (ports c).start i + ceiling m i ≤ 2*j+1 :=
    (Nat.add_le_add_left (ceiling_le m i) _).trans (c.cutoff_cap i)
  let P := fun i => (Classical.choice (c.paid_side levels bases sites i true)).rescale
    (reps.extend i)
  let Q := fun i => (Classical.choice (c.paid_side levels bases sites i false)).rescale
    (reps.extend i)
  have ok := w.certified h good big hit ad
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,vis⟩ := ok
  rw [pass_eq]
  refine ⟨?_,?_,vis⟩
  · unfold Item menus
    rw [readCutoff_eq c]
    exact item_bound P Q
  · unfold Levels menus startOf
    rw [readPorts_eq c,readCutoff_eq c]
    exact admissible_bill cap ad h.independent P Q Z

namespace Linked
variable (v : Linked h t j ps B D o)
include v

omit [DecidableEq F] in
theorem tokens_count : (tokens B D j).length = Fintype.card (Item o) := by
  have nd : (tokens B D j).Nodup := v.token_order.imp fun h e => h.ne (congrArg (priority B) e)
  have eq : (tokens B D j).toFinset = univ.image v.encode := by
    ext z
    simp [v.token_mem]
  rw [← List.toFinset_card_of_nodup nd,eq,card_image_of_injective _ v.encode_inj,card_univ]

omit [DecidableEq F] in
theorem private_queries :
    ScanCost.Private (queries (book B D j Z) j) ∧
      (queries (book B D j Z) j).length ≤ Fintype.card (Number (book B D j Z) (j+1)) := by
  let := imposed (groupOrder s Z t j)
  have a : ScanCost.Private (central o) ∧
      (central o).length ≤ Fintype.card (Levels o (j+1)) := private_central _ _ _ _ _ _
  rw [← v.queried,List.length_map] at a
  refine ⟨?_,a.2.trans_eq (Fintype.card_congr (v.equiv (j+1))).symm⟩
  exact (List.pairwise_map.mp a.1).imp (fun h =>
    ⟨fun e => h.1 (congrArg (v.equiv _) e),fun e => h.2 (congrArg (v.equiv _) e)⟩)

end Linked
end UMP.UnitRoot
