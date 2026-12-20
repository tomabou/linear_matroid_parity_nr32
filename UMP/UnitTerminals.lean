import UMP.UnitBinsEq
import UMP.UnitLeading

/-!
# Shared physical names for all terminal graphs

Each band has one extra vertex at index zero. Its table of labels is
read only at the actual vertex count. The other labels come from the
grade directory with non-leading entrances skipped.
-/
namespace UMP.UnitWall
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
open Shell.Chain Shell.Chain.Probe
variable {m : ℕ}

def names (xs : List (End n r N)) : List (Tag n r N) :=
  .helper :: (xs.filter leading).map tag

@[macro_inline] def board (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) (l : ℕ) :=
  let z := stage B p l (tickets B D p)
  fun i => names (z i)

@[macro_inline] def vertex (xs : List (Tag n r N)) (v : ℕ) := loadAt xs .helper v

omit [Field F] in
theorem names_le (xs : List (End n r N)) : (names xs).length ≤ xs.length+1 := by
  rw [names,List.length_cons,List.length_map]
  exact Nat.succ_le_succ (List.length_filter_le _ _)

namespace Here
variable (w : Here h t j ps B D p prev)
include w

theorem names_eq (l i : ℕ) :
    (board B D p l i).map (Tag.see B.atlas D) =
      Visible.names prev (Visible.bucket s Z t j (B.atlas.set p) prev l i) := by
  simp only [board,Visible.names,← w.stage_eq,names,List.map_cons,List.filter_map,List.map_map,List.map_map]
  congr 1
  have a : ((stage B p l (tickets B D p) i).filter leading) =
      (stage B p l (tickets B D p) i).filter
        (Visible.leading prev ∘ unfoldEnd s Z t j prev B D p) := by
    apply List.filter_congr
    intro z m
    exact leading_eq w.rows (w.allowed (terminal_mem (in_bin m)))
  rw [a]
  exact List.map_congr_left fun _ _ => see_label _ _

theorem count (l i : ℕ) :
    (board B D p l i).length =
      Visible.size prev (Visible.bucket s Z t j (B.atlas.set p) prev l i) := by
  rw [Visible.size,← w.names_eq,List.length_map]

theorem tag_good {x : Tag n r N} (mx : x ∈ board B D p l i) :
    Tag.Good B.atlas D x := by
  rcases List.mem_cons.mp mx with rfl|r
  · trivial
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp r
  exact label_good (w.allowed (terminal_mem (in_bin (List.mem_filter.mp m).1))) _

theorem vertex_eq (v : Visible.Vertex prev (Visible.bucket s Z t j (B.atlas.set p) prev l i)) :
    let x := vertex (board B D p l i) _ v
    Tag.Good B.atlas D x ∧ Tag.see B.atlas D x =
      Visible.key prev (Visible.bucket s Z t j (B.atlas.set p) prev l i) v := by
  obtain ⟨mem,eq⟩ := loadAt_eq (w.names_eq l i) .helper v
  exact ⟨w.tag_good mem,eq.trans (Visible.key_get _ _ _).symm⟩

theorem read_tag (v : Visible.Vertex prev (Visible.bucket s Z t j (B.atlas.set p) prev l i))
    (x : Join.PointAt s Z t j (B.atlas.set p) prev) :
    vertex (board B D p l i) _ v = name (read B D p _) x ↔
      Visible.key prev (Visible.bucket s Z t j (B.atlas.set p) prev l i) v =
        Visible.ofPos (Records.table s Z t j (B.atlas.set p) prev) x := by
  obtain ⟨mv,ev⟩ := w.vertex_eq v
  rw [← ev,← w.point x]
  exact ⟨fun e => congrArg _ e,seen_unique w.fits.sound w.rows mv (w.present x).1⟩

end Here
end UMP.UnitWall
