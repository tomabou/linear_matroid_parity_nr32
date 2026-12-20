import UMP.UnitTag

/-!
# On the physical domain, equality is a scalar comparison

The key of a child exit is its row offset. The key of an entrance is
shared by all the tickets at that step. The only other incidence is
the initial anchor, whose grade is strictly smaller.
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
variable {z v : Tag n r N}

def Present (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)
    (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (prev : Cache n r N F) (z : Tag n r N) :=
  Tag.Good B.atlas D z ∧ Visible.Present s Z t j (B.atlas.set p) prev (Tag.see B.atlas D z)

omit [Field F] in
theorem helper_present : Present B D p s Z t j prev .helper := ⟨trivial,trivial⟩

theorem denotes_ordinary (ne : z ≠ .helper) :
    denotes s Z t j H prev a D z = Visible.port s Z t j H prev (Tag.see a D z) := by
  cases z <;> first | rfl | contradiction

namespace Here
section
variable (w : Here h t j ps B D p prev)
include w

theorem witness (mz : Present B D p s Z t j prev z) (ne : z ≠ .helper) :
    ∃ e : Visible.End n r N F, e.1 ∈ Records.table s Z t j (B.atlas.set p) prev ∧
      Visible.label e = Tag.see B.atlas D z ∧
      Visible.side e = denotes s Z t j (B.atlas.set p) prev B.atlas D z := by
  cases z with
  | helper => contradiction
  | atom i b =>
    refine ⟨(Records.direct s Z t j i,b),(Records.mem_table w.contacts w.cut).mpr (.inl ⟨i,mz.2,rfl⟩),rfl,?_⟩
    cases b <;> rfl
  | enter q k =>
    obtain ⟨ch,lo,hi⟩ := mz.2
    have m := Records.mem_ladder.mpr ⟨lo,hi,Visible.head_option prev _ _⟩
    refine ⟨(_,false),(Records.mem_table w.contacts w.cut).mpr (.inr ⟨_,ch,_,_,m,rfl⟩),rfl,rfl⟩
  | exit q k i =>
    obtain ⟨ch,mem⟩ := mz.2
    exact ⟨(_,true),(Records.mem_table w.contacts w.cut).mpr (.inr ⟨_,ch,_,_,mem,rfl⟩),rfl,rfl⟩

theorem at_ticket {e : Ticket n r N} (me : e ∈ tickets B D p) (b : Bool) :
    Present B D p s Z t j prev (label e b) ∧
    denotes s Z t j (B.atlas.set p) prev B.atlas D (label e b) =
      Visible.side (explain s Z t j (B.atlas.set p) prev B.atlas D e,b) := by
  have mem : explain s Z t j (B.atlas.set p) prev B.atlas D e ∈
      Records.table s Z t j (B.atlas.set p) prev := w.table ▸ List.mem_map_of_mem me
  have a := Visible.label_spec (x := (_,b)) w.contacts w.cut mem
  have ne : label e b ≠ .helper := by rcases e with x|⟨q,l,i⟩ <;> cases b <;> simp [label]
  refine ⟨⟨label_good (w.allowed me) b,?_⟩,?_⟩
  · rw [see_label (s := s) (Z := Z) (H := B.atlas.set p) (prev := prev) (t := t) (j := j)]
    exact a.1
  · rw [denotes_ordinary ne,see_label (s := s) (Z := Z) (H := B.atlas.set p) (prev := prev)
      (t := t) (j := j)]
    exact a.2

end

variable [DecidableEq F] {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here h t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem above (mz : Present B D p s Z t j prev z) (ne : z ≠ .helper) :
    Records.beginAt s Z t j (B.atlas.set p) <
      (denotes s Z t j (B.atlas.set p) prev B.atlas D z).grade := by
  obtain ⟨⟨e,b⟩,m,_,eq⟩ := w.witness mz ne
  have f := Records.table_bounded h good big hit w.cut w.ready m
  rw [← eq]
  cases b
  · exact f.1
  exact f.2.2.1

theorem same (mz : Present B D p s Z t j prev z) (mv : Present B D p s Z t j prev v) :
    denotes s Z t j (B.atlas.set p) prev B.atlas D z =
      denotes s Z t j (B.atlas.set p) prev B.atlas D v ↔ z = v := by
  refine ⟨fun e => ?_,fun a => a ▸ rfl⟩
  by_cases nz : z = .helper
  · by_cases nv : v = .helper
    · exact nz.trans nv.symm
    have gt := w.above h good big hit mv nv
    rw [← e,nz] at gt
    exact (Nat.lt_irrefl _ gt).elim
  by_cases nv : v = .helper
  · have gt := w.above h good big hit mz nz
    rw [e,nv] at gt
    exact (Nat.lt_irrefl _ gt).elim
  obtain ⟨u,mu,hu,eu⟩ := w.witness mz nz
  obtain ⟨a,ma,ha,ea⟩ := w.witness mv nv
  apply seen_unique w.fits.sound w.rows mz.1 mv.1
  rw [← hu,← ha]
  exact Visible.port_unique h good big hit w.cut w.ready mu ma ((eu.trans e).trans ea.symm)

end Here
end UMP.UnitWall
