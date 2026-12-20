import UMP.UnitForestRow

/-! # Recovering the panel in physical order, without support lookups -/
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
open Shell.TreeBasis HI.Face.Stair.Layout Stream
variable [DecidableEq F]

variable {a' : Packet n r N F}

theorem read_pick (nd : (a'.panel s Z t j H).ids.Nodup)
    {e : Pick (Fin a'.size) ℕ} (me : e ∈ (a'.traversal s Z t j H).run.1.picks) :
    (a'.panel s Z t j H).read (Records.Plan.decode s Z t j H
      (Records.Plan.extract (a'.path e))) = ray a'.coeff a'.image e := by
  let f := (a'.traversal s Z t j H).run.1
  change f.records.Nodup at nd
  change ((f.picks[f.records.idxOf (f.decode e)]?).map (ray a'.coeff a'.image)).getD 0 = _
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show e ∈ f.picks from me)
  have hi : i.val < f.records.length := by simp [Forest.records]
  have eq : f.decode (f.picks.get i) = f.records[i.val] := by
    simp [Forest.records]
  rw [eq,nd.idxOf_getElem i.val hi,List.getElem?_eq_getElem i.isLt]
  rfl

theorem realized (d : a'.Represents s Z t j ps H prev i) {e : Pick (Fin a'.size) ℕ}
    (me : e ∈ (a'.traversal s Z t j H).run.1.picks) :
    Packet.listed s Z t j H prev i (a'.path e) ∧
    Tiny.Narrow (ray a'.coeff a'.image e) := by
  have ok := (a'.planned s Z t j H).display_independent a'.supports d.1
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp me
  have r := d.2.1 _ me (ok.ne_zero k)
  exact ⟨r.1,r.2.1⟩

namespace Here
variable (w : Here h t j ps B D p prev)
include w

theorem agrees {g : Graph n r N F} (safe : SafePath B D p g)
    (rep : (g.display (explain s Z t j (B.atlas.set p) prev B.atlas D)).Represents s Z t j ps (B.atlas.set p) prev i) (pos : 0 < i) (l : ℕ) :
    Agrees (g.solve D l).1 ((g.display (explain s Z t j (B.atlas.set p) prev B.atlas D)).panel s Z t j (B.atlas.set p)) := by
  let H := B.atlas.set p
  let r := (explain s Z t j (B.atlas.set p) prev B.atlas D)
  let a := g.display r
  let f := (a.traversal s Z t j H).run.1
  let E := a.panel s Z t j H
  have v := rep.valid w.contacts w.cut w.ready pos
  have nd : E.ids.Nodup := List.nodup_iff_injective_get.mpr fun _ _ e =>
    v.independent.injective (congrArg E.read e)
  have spec (e : Pick (Fin g.size) ℕ) (me : e ∈ f.picks) :
      members (g.answer D e) = f.decode e ∧ (g.answer D e).1.Nodup ∧
        (g.answer D e).2.value = E.read (members (g.answer D e)) := by
    obtain ⟨ls,two⟩ := realized rep me
    obtain ⟨eq,no,_⟩ := w.unpack_spec (safe e) ls
    refine ⟨eq,no,?_⟩
    change _ = E.read (unpack D (g.path e)).toFinset
    rw [eq]
    exact (Tiny.combine_eq (g.coeff e.src e.row) (g.coeff e.dst e.row)
      (g.vector e.src) (g.vector e.dst) two).trans (read_pick nd me).symm
  have picks : (g.solve D l).1.toList = f.picks.map (g.answer D) := by
    simp only [Graph.solve,List.toList_toArray,(g.picked j s Z t H r).1]
    rfl
  refine ⟨?_,nd,?_,?_⟩
  · erw [picks,List.map_map]
    exact List.map_congr_left (fun e me => (spec e me).1)
  · intro z mz
    rw [picks] at mz
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp mz
    exact (spec e me).2.2
  · intro z mz
    rw [picks] at mz
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp mz
    exact (spec e me).2.1

end Here
end UMP.UnitWall
