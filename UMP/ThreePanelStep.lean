import UMP.ThreePanelGrid
import UMP.Metric
import UMP.DictionaryThreePhase

/-!
# Tracking exactly the labels toggled by a stack

At distance three a cumulative shortest extension must remove an original
selected pair, add two unused pairs and drop two still live singletons.
The same statement is false for a general compressed shell.
-/
namespace UMP.Dictionary.Three.Batch
open Augment Finset Matrix Sum
open scoped symmDiff

variable {F : Type} [Field F] [DecidableEq F] {r n a : ℕ}
  {s t u : Selection n} {Z W Y : Finset (Fin r)} {A : PairMatrix F r n}

structure Free (t : Selection n) (W : Finset (Fin r))
    (i : ↥s) (j k : New s) (x y : ↥Z) : Prop where
  old : i.val ∈ t
  first : j.val ∉ t
  second : k.val ∉ t
  jk : j ≠ k
  left : x.val ∈ W
  right : y.val ∈ W
  xy : x ≠ y

def change (t : Selection n) (i : ↥s) (j k : New s) : Selection n :=
  insert j.val (insert k.val (t.erase i.val))

def drop (W : Finset (Fin r)) (x y : ↥Z) : Finset (Fin r) := W \ {x.val,y.val}

variable {i : ↥s} {j k : New s} {x y : ↥Z}

theorem Free.shape (f : Free t W i j k x y) :
    distance t (change t i j k) = 3 ∧
    (change t i j k).card = t.card + 1 ∧
    (W \ drop W x y).card = 2 := by
  have sub : {x.val,y.val} ⊆ W :=
    insert_subset_iff.mpr ⟨f.left,singleton_subset_iff.mpr f.right⟩
  have four : Four t (change t i j k) W (drop W x y) :=
    ⟨⟨_,f.old⟩,j.val,k.val,⟨_,f.left⟩,⟨_,f.right⟩,replace_out ⟨i.val,f.old⟩ f.first f.second,
     replace_in ⟨i.val,f.old⟩ f.first f.second,Finset.sdiff_sdiff_eq_self sub,fun e => f.jk (Subtype.ext e),
     fun e => f.xy (Subtype.ext (congrArg (fun z : ↥W => z.val) e))⟩
  refine ⟨four.length,?_,four.singles⟩
  have a₀ := card_sdiff_add_card_inter t (change t i j k)
  have b₀ := card_sdiff_add_card_inter (change t i j k) t
  rw [four.out,card_singleton] at a₀
  rw [four.incoming,card_pair four.jk,inter_comm] at b₀
  omega

theorem Free.real (f : Free t W i j k x y) :
    s ∆ change t i j k = (s ∆ t) ∪ {i.val,j.val,k.val} ∧
      Disjoint (s ∆ t) {i.val,j.val,k.val} := by
  have hi := i.property
  have hj := (mem_sdiff.mp j.property).2
  have hk := (mem_sdiff.mp k.property).2
  obtain ⟨old,first,second,_⟩ := f
  constructor
  · ext u
    simp only [Finset.symmDiff_def,change,mem_insert,mem_singleton,mem_erase,mem_union,mem_sdiff]
    grind
  · rw [disjoint_left]
    simp only [Finset.symmDiff_def,mem_insert,mem_singleton,mem_union,mem_sdiff]
    grind

theorem Free.units (f : Free t W i j k x y) (sub : W ⊆ Z) :
    Z \ drop W x y = (Z \ W) ∪ {x.val,y.val} ∧ Disjoint (Z \ W) {x.val,y.val} := by
  have hx := f.left
  have hy := f.right
  have a₀ := sub hx
  have b₀ := sub hy
  constructor
  · ext u
    simp only [drop,mem_insert,mem_singleton,mem_union,mem_sdiff]
    grind
  · rw [disjoint_left]
    simp only [mem_insert,mem_singleton,mem_sdiff]
    grind

theorem Free.accumulate (f : Free t W i j k x y)
    (sub : W ⊆ Z) (num : (Z \ W).card = 2*a) (len : distance s t = 3*a) :
    (Z \ drop W x y).card = 2*(a+1) ∧ distance s (change t i j k) = 3*(a+1) := by
  have ij : i.val ≠ j.val := fun e => (mem_sdiff.mp j.property).2 (e ▸ i.property)
  have ik : i.val ≠ k.val := fun e => (mem_sdiff.mp k.property).2 (e ▸ i.property)
  have jk : j.val ≠ k.val := fun e => f.jk (Subtype.ext e)
  have xy : x.val ≠ y.val := fun e => f.xy (Subtype.ext e)
  obtain ⟨s₀,d₀⟩ := f.units sub
  obtain ⟨s₁,d₁⟩ := f.real
  rw [s₀,card_union_of_disjoint d₀,num,card_pair xy,distance_card,s₁,
    card_union_of_disjoint d₁,← distance_card,len,card_insert_of_notMem (by simp [ij,ik]),card_pair jk]
  omega

/-- Toggling a label twice would violate the cumulative lower bound,
even if a new completed basis were used at every augmentation. -/
theorem witness (h : Completed A s Z) (b : Blocked A s)
    (sub : W ⊆ Z) (num : (Z \ W).card = 2*a) (len : distance s t = 3*a)
    (g : Gain A t u) (dist : distance t u = 3)
    (sub' : Y ⊆ W) (pair : (W \ Y).card = 2) (ok : Completed A u Y) :
    ∃ (i : ↥s) (j k : New s) (x y : ↥Z), Free t W i j k x y ∧
      change t i j k = u ∧ drop W x y = Y := by
  have cnt : (Z \ Y).card = 2*(a+1) := by
    rw [card_sdiff_of_subset (sub'.trans sub)]
    rw [card_sdiff_of_subset sub] at num
    rw [card_sdiff_of_subset sub'] at pair
    have := card_le_card sub
    omega
  have le := cumulative_bound h b (sub'.trans sub) cnt ok
  have dis : Disjoint (s ∆ t) (t ∆ u) := by
    have := distance_triangle_exact s t u
    rw [disjoint_iff_inter_eq_empty,← card_eq_zero]
    omega
  have loss := g.length
  unfold distance at dist loss
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (t \ u).card = 1 by omega)
  obtain ⟨j,k,hjk,hits⟩ := card_eq_two.mp (show (u \ t).card = 2 by omega)
  obtain ⟨x,y,hxy,hrows⟩ := card_eq_two.mp pair
  have im : i ∈ t \ u := by rw [hi]; simp
  have jm : j ∈ u \ t := by rw [hits]; simp
  have km : k ∈ u \ t := by rw [hits]; simp
  have xm := (mem_sdiff.mp (show x ∈ W \ Y by rw [hrows]; simp)).1
  have ym := (mem_sdiff.mp (show y ∈ W \ Y by rw [hrows]; simp)).1
  have i₀ : i ∈ s := by
    by_contra bad
    exact disjoint_left.mp dis (mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp im).1,bad⟩))
      (mem_union_left _ im)
  have fresh (z : Fin n) (hz : z ∈ u \ t) : z ∈ univ \ s := by
    refine mem_sdiff.mpr ⟨mem_univ _,fun bad => ?_⟩
    exact disjoint_left.mp dis (mem_union_left _ (mem_sdiff.mpr ⟨bad,(mem_sdiff.mp hz).2⟩))
      (mem_union_right _ hz)
  have i₁ := (mem_sdiff.mp im).1
  refine ⟨⟨i,i₀⟩,⟨j,fresh j jm⟩,⟨k,fresh k km⟩,⟨x,sub xm⟩,⟨y,sub ym⟩,
    ⟨i₁,(mem_sdiff.mp jm).2,(mem_sdiff.mp km).2,fun e => hjk (congrArg Subtype.val e),
      xm,ym,fun e => hxy (congrArg Subtype.val e)⟩,?_,?_⟩
  · exact (from_diffs ⟨i,i₁⟩ hi hits).symm
  · change W \ {x,y} = Y
    rw [← hrows,Finset.sdiff_sdiff_eq_self sub']

end UMP.Dictionary.Three.Batch
