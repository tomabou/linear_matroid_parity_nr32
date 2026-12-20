import UMP.HIContactScan
import UMP.HIShellLinkExact
import UMP.HIWave

/-! # A single frozen chart for every cumulative proposal on a fixed layer

All subsequent labels may be rearranged. Even rejected proposals have a
well-defined square minor and admissible support when the sizes agree. -/

namespace UMP.HI.PhaseLink
open Dictionary Config Cover Layers Finset Frozen Augment Peel Reverse Bulk
variable {F : Type} [Field F] [DecidableEq F] {n r N j k a : ℕ}
    {s u v : UMP.Selection n} {D W : Finset (Fin r)} {l : List (UMP.Selection n)}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

structure Shape (s v : UMP.Selection n) (j a : ℕ) : Prop where
  count : v.card = s.card + a
  dist : distance s v = a*(2*j+1)

omit [DecidableEq F] in
theorem shape (h : Chain A j s l v) : Shape s v j l.length :=
  ⟨h.segment.count,h.distance_eq⟩

omit [DecidableEq F] in
theorem snoc (h : Chain A j s l u) (g : Gain A u v) (e : distance u v = 2*j+1) :
    Chain A j s (l ++ [v]) v := by
  induction h with
  | nil rd => exact .step rd g e (.nil (UMP.Reserve.next_ready rd g e))
  | step rd gain he _ ih => exact .step rd gain he (ih g e)

omit [DecidableEq F] in
theorem next_shape (h : Chain A j s l u) (g : Gain A u v) (e : distance u v = 2*j+1) :
    Shape s v j (l.length+1) := by
  simpa using shape (snoc h g e)

abbrev Node (n r N : ℕ) := Vertex n r (N+1)

structure Frame (A : PairMatrix F r n) (s v : UMP.Selection n) (D : Finset (Fin r))
    (t : State (Node n r N) F) (j a : ℕ) {I : Type} [Fintype I] [DecidableEq I]
    (L : Frozen.Selection (Node n r N) I) (B : Support (Node n r N)) : Prop where
  vertex : L.vertices = band t s v ∪ D.image (unitRow n N)
  rows : ∀ i, (setup s (Blocks.active A s) N).base (L.row i) = true
  cols : ∀ i, (setup s (Blocks.active A s) N).base (L.col i) = false
  test : (L.minor t.A).det ≠ 0 ↔ Completed A v (Blocks.active A s \ D)
  cover : L.vertices = B.vertices
  roots : B.singles.card = 2*a
  mass : B.real.card = a*(2*j+1)
  stored : B.dummy = t.dummy
  labels : ((setup s (Blocks.active A s) N).frozen t j).Labels
    ((setup s (Blocks.active A s) N).view t).time B
  adm : ((setup s (Blocks.active A s) N).frozen t j).positivePart.Admissible B

theorem materialize (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (sh : Shape s v j a) (sub : D ⊆ Blocks.active A s) (size : D.card = 2*a) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (L : Frozen.Selection (Node n r N) I) (B : Support (Node n r N)),
      Frame A s v D t j a L B := by
  let Z := Blocks.active A s
  let W := Z \ D
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  obtain ⟨h,_⟩ := Certified.table_spec hs
  have init : Starts h (embed n r (N+1)) (chartAt A s N) := by
    rw [chartAt_eq h]
    exact starts_padded h
  have hr := log.chain.realizes init
  have sw : W ⊆ Z := sdiff_subset
  have rem : Z \ W = D := Finset.sdiff_sdiff_eq_self sub
  have dim : 2*v.card + W.card = r := by
    have card : W.card = Z.card - D.card := card_sdiff_of_subset sub
    have := card_le_card sub
    have := h.2
    have := sh.count
    unfold Z at *
    omega
  let e := Fintype.equivOfCardEq ((dimensions (t := v) h sw).mpr dim)
  have he := log.chain.separate.names embed_injective
  let L := place he (Dictionary.view e (side ps))
  have bi := (history_core _ (hit_data hs bound hit).1).bi
  have b := chart_sides hr bi he e
  have all : L.vertices = band t s v ∪ D.image (unitRow n N) := by
    rw [← rem]
    exact log.band_vertices e
  let B := chosen e (embed n r (N+1)) ps
  have hd : B.dummy = t.dummy := (dummy_eq e).trans log.stored.symm
  obtain ⟨sing,real⟩ := chosen_counts e he
  rw [rem,size] at sing
  obtain ⟨labels,adm⟩ := (hit_full hs bound hit).2.2.2.2 B
    ⟨push_covers he (covers e _),setup_layout.chosen_single e,chosen_real e,hd.le,
      by rw [hd]; exact filter_subset _ _⟩
  exact ⟨_,_,_,L,B,all,b.1,b.2,hr.exchange_iff e sw,chosen_vertices e he,
    sing,real.trans sh.dist,hd,labels,adm⟩

end UMP.HI.PhaseLink
