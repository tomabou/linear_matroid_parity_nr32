import UMP.DedupCore

/-!
# Full-row-rank instances with many distinct labels and a small optimum

For each positive k there are 3k ordered pairs in 4k rows. The first
endpoint of label j is the standard vector at j mod k, while the second
is private to j at row k+j. Exactly one pair of each residue class can
be selected in a maximal independent family.
-/

namespace UMP.WideExample

open Finset

variable {F : Type} [Field F] {k : ℕ}

def group (hk : 0 < k) (j : Fin (3*k)) : Fin k := ⟨j.val % k, Nat.mod_lt _ hk⟩

def rep (x : Fin k) : Fin (3*k) := ⟨x.val, by omega⟩

theorem group_rep (hk : 0 < k) (x : Fin k) : group hk (rep x) = x := by
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

def position (hk : 0 < k) : Fin (3*k) × Bool → Fin (4*k)
  | (j,false) => ⟨(group hk j).val, by omega⟩
  | (j,true) => ⟨k + j.val,by omega⟩

def input (F : Type) [Field F] (k : ℕ) (hk : 0 < k) : PairMatrix F (4*k) (3*k) :=
  Matrix.of fun i p => if i = position hk p then 1 else 0

def right (i : Fin (4*k)) : Fin (3*k) × Bool :=
  if hi : i.val < k then (rep ⟨i.val,hi⟩,false)
  else (⟨i.val-k,by omega⟩,true)

theorem position_right (hk : 0 < k) (i : Fin (4*k)) :
    position hk (right i) = i := by
  unfold right
  split
  · simp [position,group_rep]
  · apply Fin.ext
    simp only [position]
    omega

theorem identity_minor (F : Type) [Field F] (k : ℕ) (hk : 0 < k) :
    (input F k hk).submatrix id right = 1 := by
  ext i j
  simp [input,position_right,Matrix.one_apply]

theorem admissible (F : Type) [Field F] (k : ℕ) (hk : 0 < k) :
    Admissible (input F k hk) := by
  refine ⟨by omega,le_antisymm ?_ ?_⟩
  · simpa using (input F k hk).rank_le_card_height
  · have le := (input F k hk).rank_submatrix_le id right
    simpa [identity_minor] using le

theorem private_injective (hk : 0 < k) {i j : Fin (3*k)}
    (eq : position hk (i,true) = position hk (j,true)) : i = j := by
  have a := congrArg Fin.val eq
  simp only [position] at a
  omega

theorem distinct (F : Type) [Field F] (k : ℕ) (hk : 0 < k) :
    Function.Injective (Dedup.word (input F k hk)) := by
  intro i j h
  by_contra ne
  have a := congrFun h (position hk (i,true),true)
  have e : position hk (i,true) ≠ position hk (j,true) := fun he => ne (private_injective hk he)
  simp [Dedup.word,input,e] at a

variable {hk : 0 < k} {s : Selection (3*k)}

theorem independent_iff :
    Independent (input F k hk) s ↔ Set.InjOn (group hk) ↑s := by
  constructor
  · intro hs i hi j hj e
    have a : columns (input F k hk) s (⟨i,hi⟩,false) =
        columns (input F k hk) s (⟨j,hj⟩,false) := by
      funext r
      have ee : position hk (i,false) = position hk (j,false) := Fin.ext (congrArg (@Fin.val k) e)
      simp [columns,input,ee]
    exact congrArg (fun p : ↥s × Bool => p.1.val) (LinearIndependent.injective hs a)
  · intro inj
    let f : ↥s × Bool → Fin (4*k) := fun p => position hk (p.1.val,p.2)
    have hf : Function.Injective f := by
      rintro ⟨⟨i,hi⟩,a⟩ ⟨⟨j,hj⟩,b⟩ he
      have ev := congrArg Fin.val he
      cases a <;> cases b <;> simp only [f,position] at ev
      · have e := inj hi hj (Fin.ext ev)
        subst j
        rfl
      · omega
      · omega
      · have e : i = j := by omega
        subst j
        rfl
    have eq : columns (input F k hk) s = (Pi.basisFun F (Fin (4*k))) ∘ f := by
      funext p i
      simp [columns,input,f,Pi.basisFun_apply,Pi.single_apply]
    rw [Independent,eq]
    exact (Pi.basisFun F (Fin (4*k))).linearIndependent.comp f hf

theorem bound (hs : Independent (input F k hk) s) : s.card ≤ k := by
  have e := card_image_of_injOn (s := s) (independent_iff.mp hs)
  have a := card_le_univ (s.image (group hk))
  simpa [e] using a

theorem maximum (F : Type) [Field F] (k : ℕ) (hk : 0 < k) :
    ∃ t : Selection (3*k), Optimal (input F k hk) t ∧ t.card = k := by
  let t := (univ : Finset (Fin k)).image rep
  have inj : Function.Injective (rep (k := k)) :=
    Function.LeftInverse.injective (group_rep hk)
  have card : t.card = k := by simp [t,card_image_of_injective _ inj]
  refine ⟨t,⟨independent_iff.mpr ?_,fun _ hs => (bound hs).trans card.ge⟩,card⟩
  intro i hi j hj e
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  obtain ⟨y,_,rfl⟩ := mem_image.mp hj
  rw [group_rep,group_rep] at e
  rw [e]

theorem blocked (hs : Independent (input F k hk) s)
    (hb : ∀ i, i ∉ s → ¬Independent (input F k hk) (insert i s)) :
    Optimal (input F k hk) s ∧ s.card = k := by
  have inj := independent_iff.mp hs
  have all : s.image (group hk) = univ := by
    apply eq_univ_of_forall
    intro x
    by_contra missing
    have out : rep x ∉ s := fun h => missing (mem_image.mpr ⟨_,h,group_rep hk x⟩)
    apply hb _ out
    apply independent_iff.mpr
    intro i hi j hj eq
    rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
    · rfl
    · exact (missing (mem_image.mpr ⟨j,hj,eq.symm.trans (group_rep hk x)⟩)).elim
    · exact (missing (mem_image.mpr ⟨i,hi,eq.trans (group_rep hk x)⟩)).elim
    · exact inj hi hj eq
  have card : s.card = k := by rw [← card_image_of_injOn inj,all,card_univ,Fintype.card_fin]
  exact ⟨⟨hs,fun _ ht => (bound ht).trans card.ge⟩,card⟩

end UMP.WideExample
