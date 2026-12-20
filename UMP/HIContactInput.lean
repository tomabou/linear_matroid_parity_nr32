import UMP.HIContactBlocks
import UMP.HIFreezeProofInput

/-!
# One grading for all choices of the two released roots

The table, active roots, grades and columns are read from the hit. No
guess of a completion, matching, or nonsingular submatrix is required.
-/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset Frozen Model.Frame Augment Peel
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

def levels (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (j : ℕ) (x y : Vertex n r (N+1)) :=
  let c := setup s (liveRoots t) N
  (c.frozen t j).positivePart.grade c.base (band t s (project s t x y))

def diagonalTable (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (j : ℕ) (x y : Vertex n r (N+1)) :=
  let c := setup s (liveRoots t) N
  (c.frozen t j).positivePart.byGrade c.base (band t s (project s t x y)) t.A

theorem graded_choice (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) {D : Finset (Fin r)}
    (sub : D ⊆ Blocks.active A s) (two : D.card = 2) :
    let v := project s t x y
    let R := required t s v ∪ D.image (unitRow n N)
    let C := incoming t s v
    Free (diagonalTable s t j x y) R C ↔ Free t.A R C := by
  intro v R C
  let Z := Blocks.active A s
  let W := Z \ D
  let c := setup s Z N
  let P := (c.frozen t j).positivePart
  obtain ⟨ps,log⟩ := hit_log hs bound hit
  obtain ⟨h,_⟩ := Certified.table_spec hs
  have init : Starts h (embed n r (N+1)) (chartAt A s N) := by
    rw [chartAt_eq h]
    exact starts_padded h
  have hr := log.chain.realizes init
  have sw : W ⊆ Z := sdiff_subset
  have rem : Z \ W = D := Finset.sdiff_sdiff_eq_self sub
  have dim : 2*v.card + W.card = r := by
    have size : v.card = s.card + 1 := (hit_shape hs bound hit).1
    have card : W.card = Z.card - D.card := card_sdiff_of_subset sub
    have := card_le_card sub
    have := h.2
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
  obtain ⟨rows,cols⟩ := split_band all b.1 b.2
  let B := chosen e (embed n r (N+1)) ps
  have hd : B.dummy = t.dummy := (dummy_eq e).trans log.stored.symm
  obtain ⟨sing,real⟩ := chosen_counts e he
  rw [rem,two] at sing
  have adm : P.Admissible B := ((hit_full hs bound hit).2.2.2.2 B
    ⟨push_covers he (covers e _),setup_layout.chosen_single e,chosen_real e,hd.le,
      by rw [hd]; exact filter_subset _ _⟩).2
  have outside : ∀ H ∈ P.cuts, ∀ z ∈ D.image (unitRow n N), z ∉ H := by
    intro H hh z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    apply adm.outside _ hh
    rw [← rem] at hi
    exact mem_image.mpr ⟨_,mem_image.mpr ⟨i,hi,rfl⟩,rfl⟩
  have len : (B.real.card : ℤ) = 1 * P.d := by
    have hlen : B.real.card = 2*j+1 := real.trans (hit_shape hs bound hit).2
    change (B.real.card : ℤ) = 1 * (2*(j:ℤ)+1)
    omega
  have eq := adm.det_byGrade (s := 1) (L := L) (hit_full hs bound hit).2.2.2.1
    (chosen_vertices e he) sing len bi
  have filt : diagonalTable s t j x y = P.byGrade c.base L.vertices t.A := by
    rw [all,Chart.byGrade_union c.base t.A outside,diagonalTable,hit_roots hs bound hit]
  change Free _ (required t s v ∪ D.image (unitRow n N)) (incoming t s v) ↔
    Free _ (required t s v ∪ D.image (unitRow n N)) (incoming t s v)
  rw [filt,← rows,← cols,free_minor,free_minor,eq]

theorem graded_independent (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let v := project s t x y
    let R := required t s v
    let C := incoming t s v
    let B := diagonalTable s t j x y
    let g := levels s t j x y
    Independent A v ↔ BlockFree (fun a b => B b a) g C R ∧
      BlockFree B g (R ∪ (liveRoots t).image (unitRow n N)) C := by
  intro v R C B g
  have gd : Graded B g := fun _ _ nz => (Chart.byGrade_ne nz).1
  obtain ⟨_,log⟩ := hit_log hs bound hit
  obtain ⟨sub,two⟩ := hit_spent hs bound hit
  have count := (hit_choice hs bound hit sub two).1
  rw [← gd.transpose.blocks,← gd.blocks,hit_roots hs bound hit,
      ← two_rows unitRow_inj log.band_disjoint count]
  refine (hit_complete_iff hs bound hit).trans ?_
  constructor
  · rintro ⟨D,m,h,f⟩
    exact ⟨D,m,h,(graded_choice hs bound hit m h).mpr f⟩
  · rintro ⟨D,m,h,f⟩
    exact ⟨D,m,h,(graded_choice hs bound hit m h).mp f⟩

end UMP.HI.Reverse
