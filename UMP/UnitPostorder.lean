import UMP.UnitChildCharge
import UMP.WallFoldPost

/-!
# Postorder over physical wall slots

The computation has a single mutable directory indexed by the creation
time and representative. No descendant data is copied when installing
the array pointer for a parent. The scalar schedule, including all
intermediate caches, is coupled to the logged batch implementation.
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
open Shell.TreeBasis HI.Face.Stair.Layout Stream
variable [DecidableEq F]

def post (B : Catalog n r N F) : List (ID n r N) → Bank n r N F × ℕ
  | [] => (fun _ _ => #[],0)
  | p :: l =>
    let a := post B l
    let z := installRows B a.1 p
    (Function.update a.1 p z.1,a.2+z.2)

def boundPost (B : Catalog n r N F) (j : ℕ) (l : List (ID n r N))
    (a : Out n r N F) (z : ℕ) :=
  10000000*((j+1)*(a.rows+a.slots+l.length)+(a.contacts+a.anchors+a.wires)+
    (l.map (visits B)).sum+z)

namespace Here
variable {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here h t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem next :
    let H := B.atlas.set p
    let f := frame s Z t j H prev
    let v := Join.finalBatch s Z t j H prev (ds.map Step2.pivot) f
    let ys := v.1.map fun g => g.panel s Z t j H
    Aligned B.atlas (Function.update D p (installRows B D p).1)
      (fun C => if C = H then fun k => ys[k-1]?.getD blank else prev C) := by
  intro H f v ys q mq k'
  dsimp only
  by_cases eq : q = p
  · subst q
    rw [Function.update_self,ite_eq_left (show B.atlas.set p = H from rfl)]
    exact w.harvest_eq h good big hit k'
  have ne : B.atlas.set q ≠ H := fun e => eq (w.fits.sound.inj mq w.inRing e)
  rw [Function.update_of_ne eq,ite_eq_right ne]
  exact w.rows q mq _

theorem batch_count :
    let H := B.atlas.set p
    let f := frame s Z t j H prev
    let v := Join.finalBatch s Z t j H prev (ds.map Step2.pivot) f
    v.1.length = limit s Z t j H := by
  dsimp only
  rw [← (w.served h good big hit).1,List.length_map,w.length h good big hit]

end Here

variable {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (fit : Fits B s Z t j (ds.map Step2.pivot))
include good big hit fit

theorem post_spec (l : List (ID n r N)) (inRing : ∀ p ∈ l, p ∈ B.atlas.ring)
    (order : (l.map B.atlas.set).Pairwise (fun U V => ¬ U ⊂ V))
    (closed : ∀ J ∈ l.map B.atlas.set, J ∈ cuts s Z t j ∧
      ∀ C ∈ cuts s Z t j, C ⊂ J → C ∈ l.map B.atlas.set) :
    let a := Prune.integrated s Z t j (ds.map Step2.pivot) (l.map B.atlas.set)
    Aligned B.atlas (post B l).1 a.1.1.cache ∧ (post B l).2 ≤ boundPost B j l a.1.1 a.2 := by
  induction l with
  | nil => exact ⟨fun _ _ _ => agrees_blank,Nat.zero_le _⟩
  | cons p l ih =>
    rw [List.map_cons] at order closed
    obtain ⟨first,pw⟩ := List.pairwise_cons.mp order
    obtain ⟨cut,under⟩ := closed _ List.mem_cons_self
    let H := B.atlas.set p
    let rest := l.map B.atlas.set
    have tail : ∀ K ∈ rest, K ∈ cuts s Z t j ∧ ∀ C ∈ cuts s Z t j, C ⊂ K → C ∈ rest := by
      intro K mk
      obtain ⟨m,w⟩ := closed K (.tail _ mk)
      refine ⟨m,fun C mc sub => ?_⟩
      exact (List.mem_cons.mp (w C mc sub)).resolve_left
        (fun eq => first K mk (eq ▸ sub))
    obtain ⟨rows,paid⟩ := ih (fun q mq => inRing q (.tail _ mq)) pw tail
    let log := ds.map Step2.pivot
    let a := Prune.integrated s Z t j log rest
    have c := scheduleLog_contacts h good big hit
    have valid : ChildrenOK s Z t j log H a.1.1.cache := by
      unfold a log
      rw [(Prune.integrated_spec h good big hit pw tail).1,Prune.erase,cache_eq]
      have ok := Join.foldSweep_models h good big hit
      intro C ch
      exact ((ok.within c).correct c good big hit).induct pw tail C
        ((List.mem_cons.mp (under _ ch.1 ch.2.1)).resolve_left
          (Finset.ssubset_iff_subset_ne.mp ch.2.1).2)
    have w : Here h t j log B (post B l).1 p a.1.1.cache :=
      ⟨fit,rows,inRing _ List.mem_cons_self,c,valid⟩
    refine ⟨w.next h good big hit,?_⟩
    have cost := w.installRows_price h good big hit
    have len := w.batch_count h good big hit
    dsimp only [a,rest,log] at cost len
    refine (Nat.add_le_add paid cost).trans ?_
    simp only [List.map_cons,Prune.integrated,boundPost,List.length_map,len,
      List.sum_cons,List.length_cons]
    exact le_of_eq (by ring)

end UMP.UnitWall
