import UMP.Problem
import Mathlib.Data.List.Sublists

/-!
# Enumerating one exact odd-distance layer

A gain by one at distance 2a+1 drops a old labels and inserts a+1
new ones. Fixed-size sublists enumerate these choices directly. A phase
can remove previously touched labels from the two input lists before
any subset is generated.
-/
namespace UMP.Candidates

open scoped symmDiff

variable {n : ℕ} {b s t x y : Selection n} {a : ℕ}

def labels (s : Selection n) : List (Fin n) :=
  (List.finRange n).filter (· ∈ s)

@[simp] theorem mem_labels {i : Fin n} : i ∈ labels s ↔ i ∈ s := by
  simp [labels]

theorem labels_nodup (s : Selection n) : (labels s).Nodup :=
  (List.nodup_finRange n).filter _

theorem length_labels (s : Selection n) : (labels s).length = s.card := by
  have h : (labels s).toFinset = s := by ext; simp
  rw [← List.toFinset_card_of_nodup (labels_nodup s),h]

def picks (s : Selection n) (a : ℕ) : List (Selection n) :=
  ((labels s).sublistsLen a).map List.toFinset

theorem length_picks (s : Selection n) (a : ℕ) :
    (picks s a).length = s.card.choose a := by
  rw [picks,List.length_map,List.length_sublistsLen,length_labels]

theorem mem_picks : t ∈ picks s a ↔ t ⊆ s ∧ t.card = a := by
  constructor
  · intro ht
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ht
    obtain ⟨h,hc⟩ := List.mem_sublistsLen.mp hl
    exact ⟨fun _ hi => mem_labels.mp (h.subset (List.mem_toFinset.mp hi)),
      (List.toFinset_card_of_nodup ((labels_nodup s).sublist h)).trans hc⟩
  · rintro ⟨h,hc⟩
    let l := (labels s).filter (· ∈ t)
    have ht : l.toFinset = t := by
      ext i
      simp only [l,List.mem_toFinset,List.mem_filter,mem_labels,decide_eq_true_eq]
      exact ⟨And.right,fun hi => ⟨h hi,hi⟩⟩
    have hn : l.Nodup := (labels_nodup s).filter _
    refine List.mem_map.mpr ⟨l,List.mem_sublistsLen.mpr ⟨List.filter_sublist,?_⟩,ht⟩
    rw [← List.toFinset_card_of_nodup hn,ht,hc]

/-- Previously touched labels b never enter the product of choices. -/
def restricted (b s : Selection n) (a : ℕ) : List (Selection n) :=
  ((picks (s \ b) a) ×ˢ (picks (sᶜ \ b) (a+1))).map
    fun d => (s \ d.1) ∪ d.2

theorem length_restricted (b s : Selection n) (a : ℕ) :
    (restricted b s a).length =
      (s \ b).card.choose a * (sᶜ \ b).card.choose (a+1) := by
  rw [restricted,List.length_map,List.length_product,length_picks,length_picks]

private theorem recover (hx : x ⊆ s \ b) (hy : y ⊆ sᶜ \ b) :
    s \ ((s \ x) ∪ y) = x ∧ ((s \ x) ∪ y) \ s = y := by
  have fx (i) (h : i ∈ x) := (Finset.mem_sdiff.mp (hx h)).1
  have fy (i) (h : i ∈ y) := Finset.mem_compl.mp (Finset.mem_sdiff.mp (hy h)).1
  constructor <;> ext i <;> specialize fx i <;> specialize fy i <;>
    simp only [Finset.mem_sdiff,Finset.mem_union] <;> tauto

private theorem diff_sizes :
    (s \ t).card = a ∧ (t \ s).card = a+1 ↔
    t.card = s.card + 1 ∧ distance s t = 2*a+1 := by
  have l := Finset.card_sdiff_add_card_inter s t
  have r := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at r
  unfold distance
  omega

theorem mem_restricted :
    t ∈ restricted b s a ↔ t.card = s.card + 1 ∧ distance s t = 2*a+1 ∧
      Disjoint b (s ∆ t) := by
  rw [← and_assoc,← diff_sizes,Finset.symmDiff_def,Finset.disjoint_left]
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨hx,hy⟩ := List.mem_product.mp hp
    obtain ⟨hx,hxc⟩ := mem_picks.mp hx
    obtain ⟨hy,hyc⟩ := mem_picks.mp hy
    obtain ⟨h₁,h₂⟩ := recover hx hy
    dsimp only
    rw [h₁,h₂]
    refine ⟨⟨hxc,hyc⟩,?_⟩
    intro i hi hu
    rcases Finset.mem_union.mp hu with h | h
    · exact (Finset.mem_sdiff.mp (hx h)).2 hi
    · exact (Finset.mem_sdiff.mp (hy h)).2 hi
  · rintro ⟨⟨hx,hy⟩,hd⟩
    refine List.mem_map.mpr ⟨(s \ t,t \ s),List.mem_product.mpr
      ⟨mem_picks.mpr ⟨?_,hx⟩,mem_picks.mpr ⟨?_,hy⟩⟩,?_⟩
    · exact fun i h => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1,
        fun hb => hd hb (Finset.mem_union.mpr (.inl h))⟩
    · exact fun i h => Finset.mem_sdiff.mpr
        ⟨Finset.mem_compl.mpr (Finset.mem_sdiff.mp h).2,
          fun hb => hd hb (Finset.mem_union.mpr (.inr h))⟩
    · ext i
      simp only [Finset.mem_union,Finset.mem_sdiff]
      tauto

def layer (s : Selection n) (a : ℕ) : List (Selection n) := restricted ∅ s a

theorem mem_layer {s t : Selection n} {a : ℕ} :
    t ∈ layer s a ↔ t.card = s.card + 1 ∧ distance s t = 2*a+1 := by
  simp [layer,mem_restricted]

theorem length_layer (s : Selection n) (a : ℕ) :
    (layer s a).length = s.card.choose a * (n - s.card).choose (a+1) := by
  simp [layer,length_restricted,Finset.card_compl]

theorem nodup_picks (s : Selection n) (a : ℕ) : (picks s a).Nodup := by
  have hp : (picks s a).toFinset = s.powersetCard a := by
    ext
    simp only [List.mem_toFinset,mem_picks,Finset.mem_powersetCard]
  rw [List.nodup_iff_length_dedup_eq,← List.card_toFinset,hp,Finset.card_powersetCard,
    length_picks]

theorem nodup_restricted (b s : Selection n) (a : ℕ) : (restricted b s a).Nodup := by
  refine List.Nodup.map_on ?_ ((nodup_picks _ _).product (nodup_picks _ _))
  rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
  obtain ⟨hx,hy⟩ := List.mem_product.mp h
  obtain ⟨hx',hy'⟩ := List.mem_product.mp h'
  obtain ⟨h₁,h₂⟩ := recover (mem_picks.mp hx).1 (mem_picks.mp hy).1
  obtain ⟨h₃,h₄⟩ := recover (mem_picks.mp hx').1 (mem_picks.mp hy').1
  dsimp only at he
  rw [he] at h₁ h₂
  exact Prod.ext (h₁.symm.trans h₃) (h₂.symm.trans h₄)

theorem nodup_layer (s : Selection n) (a : ℕ) : (layer s a).Nodup :=
  nodup_restricted _ _ _

/-- With a phase opened at u, only labels in both selections may be
deleted. Only labels outside both selections may be inserted. -/
theorem length_phase (u s : Selection n) (a : ℕ) :
    (restricted (u ∆ s) s a).length =
      (u ∩ s).card.choose a * (n - (u ∪ s).card).choose (a+1) := by
  have hd : s \ (u ∆ s) = u ∩ s := by
    ext i
    simp only [Finset.symmDiff_def,Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
    tauto
  have hi : sᶜ \ (u ∆ s) = (u ∪ s)ᶜ := by
    ext i
    simp only [Finset.symmDiff_def,Finset.mem_sdiff,Finset.mem_union,Finset.mem_compl]
    tauto
  rw [length_restricted,hd,hi,Finset.card_compl,Fintype.card_fin]

end UMP.Candidates
