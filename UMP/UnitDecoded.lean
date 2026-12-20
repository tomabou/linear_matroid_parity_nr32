import UMP.UnitUnpack

/-! # Exact list decoding, including the number of copied indices -/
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
open Records.Plan

namespace Here
variable {xs : List (Ticket n r N)} {z : Ticket n r N}
variable (w : Here h t j ps B D p prev)
include w

theorem piece_spec (ok : ∀ z ∈ xs, z ∈ tickets B D p)
    (l : Packet.listed s Z t j (B.atlas.set p) prev i (xs.map (explain s Z t j (B.atlas.set p) prev B.atlas D)))
    (mz : z ∈ xs) :
    (piece D ((tops xs).get fun _ => 0) z).Nodup ∧
    ∀ e, e ∈ piece D ((tops xs).get fun _ => 0) z ↔
      Lands (extract (xs.map (explain s Z t j (B.atlas.set p) prev B.atlas D))) ((explain s Z t j (B.atlas.set p) prev B.atlas D) z) e := by
  rcases z with e|⟨q,k,o⟩
  · simp [piece,Lands,explain,Records.direct,eq_comm]
  have mq := (w.allowed (ok _ mz)).1
  let f := (explain s Z t j (B.atlas.set p) prev B.atlas D)
  let d := extract (xs.map f)
  have mt : f (.inr (q,k,o)) ∈ xs.map f := List.mem_map_of_mem mz
  have pos : 0 < k := table_pos w.contacts w.cut (l.1 _ mt)
  have eq : d.choose (B.atlas.set q) k = o.map (UnitWall.support D q k) :=
    extract_choose l.2.1 mt rfl
  have mx : (tops xs).get (fun _ => 0) q = d.count (B.atlas.set q) :=
    tops_eq w.fits.sound mq (fun z m => w.allowed (ok z m))
  simp only [piece,mx,Lands,explain,Records.materialize,reduceCtorEq,false_or,
    Sum.inr.injEq,exists_eq_left']
  split
  · next h =>
    have t : d.terminal (B.atlas.set q) = (o.map (UnitWall.support D q k)).getD ∅ := by
      rw [terminal,← h,ite_eq_right (Nat.ne_of_gt pos),eq]
    change _ ∧ ∀ e, _ ↔ k = d.count (B.atlas.set q) ∧ e ∈ d.terminal (B.atlas.set q)
    rw [t]
    cases o with
    | none => simp
    | some u =>
      have hi : u < (D q k).size := index_bound (w.allowed (ok _ mz)).2
      have nd := (w.rows q mq k).support _ ((w.rows q mq k).item hi).1
      exact ⟨nd,fun _ => (and_iff_right h).symm.trans
        (and_congr_right fun _ => List.mem_toFinset.symm)⟩
  next ne =>
    exact ⟨List.nodup_nil,fun _ =>
      ⟨fun m => (List.not_mem_nil m).elim,fun a => (ne a.1).elim⟩⟩

theorem unpack_spec (ok : ∀ z ∈ xs, z ∈ tickets B D p)
    (l : Packet.listed s Z t j (B.atlas.set p) prev i (xs.map (explain s Z t j (B.atlas.set p) prev B.atlas D))) :
    (unpack D xs).toFinset = decode s Z t j (B.atlas.set p) (extract (xs.map (explain s Z t j (B.atlas.set p) prev B.atlas D))) ∧
    (unpack D xs).Nodup ∧ (unpack D xs).length = i := by
  have eq : (unpack D xs).toFinset =
      decode s Z t j (B.atlas.set p) (extract (xs.map (explain s Z t j (B.atlas.set p) prev B.atlas D))) := by
    ext e
    rw [List.mem_toFinset,unpack,List.mem_flatMap,lands_union w.contacts w.cut l]
    constructor
    · rintro ⟨z,mz,me⟩
      exact ⟨_,List.mem_map_of_mem mz,((w.piece_spec ok l mz).2 e).mp me⟩
    rintro ⟨u,mu,me⟩
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mu
    exact ⟨_,mz,((w.piece_spec ok l mz).2 e).mpr me⟩
  have nd : (unpack D xs).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun z m => (w.piece_spec ok l m).1,?_⟩
    have dist := l.2.1.nodup
    rw [List.Nodup,List.pairwise_map] at dist
    refine dist.imp_of_mem fun {u v} mu mv ne => List.disjoint_left.mpr fun e eu ev => ?_
    exact ne (lands_unique w.contacts w.cut w.ready l (List.mem_map_of_mem mu)
      (List.mem_map_of_mem mv) (((w.piece_spec ok l mu).2 e).mp eu)
        (((w.piece_spec ok l mv).2 e).mp ev))
  exact ⟨eq,nd,by rw [← List.toFinset_card_of_nodup nd,eq]
                  exact (l.spec w.contacts w.cut w.ready).2.1⟩

end Here
end UMP.UnitWall
