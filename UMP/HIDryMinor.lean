import UMP.HIDryZone

/-! # A contact free of auxiliary vertices gives a nonsingular original submatrix -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {c : Config V} {s t : State V F} {k m : ℕ} {x y z u v : V} {f : Fork V}
    {P : State V F → Prop} {A : V → V → F}

open Finset Peel
theorem CleanHit.minor {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : c.CleanHit A s k x y) (L : Frozen.Selection V ι)
    (mem : ∀ z, z ∈ L.vertices ↔ zone s x y z)
    (cols : ∀ i, c.base (L.col i) = false) :
    (L.minor A).det ≠ 0 := by
  apply (free_minor L).mp
  apply free_rest.mp
  suffices h : rest A (univ.image L.row) (univ.image L.col) = ∅ from by
    rw [h]
    intro f e z m
    simp at m
  obtain ⟨sub,closed,_⟩ := rest_spec A (univ.image L.row) (univ.image L.col)
  have ms z (hz : z ∈ rest A (univ.image L.row) (univ.image L.col)) :
      zone s x y z := (mem z).mp (mem_union_right _ (sub hz))
  have side z (hz : z ∈ univ.image L.col) : c.base z = false := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact cols i
  apply a.empty ms
  intro z hz u mu adj
  have nz := (a.core.bi.col (side _ (sub hz))).mp adj.symm
  have base := (a.core.bi _ _ nz).1
  have ru : u ∈ univ.image L.row :=
    (mem_union.mp ((mem u).mpr mu)).resolve_right fun h =>
      Bool.noConfusion (base.symm.trans (side u h))
  rw [a.reg.same _ _ (a.clear mu) (a.clear (ms _ hz))] at nz
  obtain ⟨w,hw,ne,edge⟩ := closed _ hz u ru nz
  exact ⟨w,hw,ne,(a.reg.adj (a.clear mu) (a.clear (ms w hw))).mpr (.inl edge)⟩

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem clean_data (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (no : ∀ z ∈ t.path x ++ t.path y, ¬ OnDummy t z) :
    (setup s (Blocks.active A s) N).CleanHit (chartAt A s N) t j x y := by
  let c := setup s (Blocks.active A s) N
  have a := (metered_input hs bound k).2.2.2.2.2
  rw [hit] at a
  change c.model.Hit (c.Context (c.History (chartAt A s N))) t j x y at a
  obtain ⟨ctx,lx,ly,_⟩ := hit_data hs bound hit
  obtain ⟨_,tr⟩ := ctx.1.2.2.2
  have bank : c.Bank := setup_bank bound
  have start : c.Seed (chartAt A s N) := seed (Blocks.table A s)
  have reg := start.region_trace bank (fun z h => (setup_lines.distinct z h).symm) tr
  have support : ∀ u v, Adj (chartAt A s N) u v → u ∈ c.roots ∨ u ∈ c.input := by
    obtain ⟨h,_⟩ := Certified.table_spec hs
    rw [chartAt_eq h]
    exact support_padded h
  have data := (start.stage support).trace bank tr
  exact cleanHit_of_data reg
    (reg.clean (ctx.2.2.1.walks.path x lx) (fun z m => no z (List.mem_append_left _ m)))
    (reg.clean (ctx.2.2.1.walks.path y ly) (fun z m => no z (List.mem_append_right _ m)))
    ctx.2.2.1 ctx.2.2.2 (history_core _ ctx) ctx.1.1.entry data a

end UMP.HI.Reverse
