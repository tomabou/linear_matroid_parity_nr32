import UMP.TwoSatDefs

/-!
# Propagation through the binary implication graph

For every clause (x or y) the graph contains the arcs from the complement
of x to y and from the complement of y to x. Each sweep stores newly
reached literals in a finite set. The number of sweeps is bounded by the
number of distinct literals occurring in the clauses, even if the seed
also contains literals absent from the input.
-/

namespace UMP.TwoSat

open Finset

variable {V : Type}

def flip (x : Lit V) : Lit V := (x.1, !x.2)

def Agrees (f : V → Bool) (s : Finset (Lit V)) : Prop :=
  ∀ x ∈ s, f x.1 = x.2

def Links (c : Clause V) (s t : Finset (Lit V)) : Prop :=
  (flip c.1 ∈ s → c.2 ∈ t) ∧ (flip c.2 ∈ s → c.1 ∈ t)

def Closed (C : List (Clause V)) (s : Finset (Lit V)) : Prop :=
  ∀ c ∈ C, Links c s s

def Clean (s : Finset (Lit V)) : Prop :=
  ∀ x ∈ s, flip x ∉ s

variable {f : V → Bool} {c : Clause V} {s t : Finset (Lit V)} {C : List (Clause V)}

theorem Agrees.clean (h : Agrees f s) : Clean s := by
  intro x hx hn
  have h1 := h x hx
  have h2 : f x.1 = !x.2 := h (flip x) hn
  rw [h1] at h2
  cases he : x.2 <;> simp [he] at h2

theorem Agrees.not_eq (h : Agrees f s) {x : Lit V} (hx : flip x ∈ s) : f x.1 ≠ x.2 := by
  have h1 : f x.1 = !x.2 := h (flip x) hx
  cases he : x.2 <;> simp [he] at h1 ⊢ <;> exact h1

variable [DecidableEq V]

def pool (C : List (Clause V)) : Finset (Lit V) :=
  (C.map Prod.fst).toFinset ∪ (C.map Prod.snd).toFinset

theorem pool_left (hc : c ∈ C) : c.1 ∈ pool C :=
  mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hc))

theorem pool_right (hc : c ∈ C) : c.2 ∈ pool C :=
  mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hc))

theorem pool_length (C : List (Clause V)) : (pool C).card ≤ 2*C.length := by
  unfold pool
  apply (card_union_le _ _).trans
  simpa only [List.length_map, Nat.two_mul] using Nat.add_le_add
    (List.toFinset_card_le (C.map Prod.fst)) (List.toFinset_card_le (C.map Prod.snd))

def fire (c : Clause V) (s : Finset (Lit V)) : Finset (Lit V) :=
  let t := if flip c.1 ∈ s then insert c.2 s else s
  if flip c.2 ∈ s then insert c.1 t else t

theorem fire_mem {x : Lit V} :
    x ∈ fire c s ↔ x ∈ s ∨ (flip c.1 ∈ s ∧ x = c.2) ∨ (flip c.2 ∈ s ∧ x = c.1) := by
  unfold fire
  dsimp only
  split <;> split <;> simp_all [or_comm, or_assoc]

theorem fire_le (c : Clause V) (s : Finset (Lit V)) : s ⊆ fire c s :=
  fun _ h => fire_mem.mpr (.inl h)

/-- One deterministic pass over the two implications of each clause. -/
def sweep : List (Clause V) → Finset (Lit V) → Finset (Lit V)
  | [], s => s
  | c :: cs, s => sweep cs (fire c s)

theorem sweep_le (C : List (Clause V)) (s : Finset (Lit V)) : s ⊆ sweep C s := by
  induction C generalizing s with
  | nil => exact Subset.rfl
  | cons c cs ih => exact (fire_le c s).trans (ih _)

theorem sweep_mem {x : Lit V} (h : x ∈ sweep C s) : x ∈ s ∨ x ∈ pool C := by
  induction C generalizing s with
  | nil => exact .inl h
  | cons c cs ih =>
    rcases ih (s := fire c s) h with hold | hp
    · rcases fire_mem.mp hold with hs | ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact .inl hs
      · exact .inr (pool_right (List.mem_cons_self ..))
      · exact .inr (pool_left (List.mem_cons_self ..))
    · right
      simp only [pool,List.map_cons,List.toFinset_cons,mem_union,mem_insert] at hp ⊢
      exact hp.imp Or.inr Or.inr

theorem sweep_links (hc : c ∈ C) : Links c s (sweep C s) := by
  induction C generalizing s with
  | nil => contradiction
  | cons x cs ih =>
    rw [sweep]
    rcases List.mem_cons.mp hc with rfl | h
    · exact ⟨fun hx => sweep_le _ _ (fire_mem.mpr (.inr (.inl ⟨hx,rfl⟩))),
        fun hy => sweep_le _ _ (fire_mem.mpr (.inr (.inr ⟨hy,rfl⟩)))⟩
    · have ht := ih (s := fire x s) h
      exact ⟨fun hx => ht.1 (fire_le x s hx),fun hy => ht.2 (fire_le x s hy)⟩

theorem sweep_agrees (hc : Sat C f) (h : Agrees f s) : Agrees f (sweep C s) := by
  induction C generalizing s with
  | nil => exact h
  | cons c cs ih =>
    have hg := hc c (List.mem_cons_self ..)
    refine ih (s := fire c s) (fun x hx => hc x (List.mem_cons_of_mem c hx)) ?_
    intro x hx
    rcases fire_mem.mp hx with hs | ⟨hp,rfl⟩ | ⟨hp,rfl⟩
    · exact h _ hs
    · exact hg.resolve_left (h.not_eq hp)
    · exact hg.resolve_right (h.not_eq hp)

theorem decrease (h : sweep C s ≠ s) :
    (pool C \ sweep C s).card < (pool C \ s).card := by
  have hs : s ⊂ sweep C s := ⟨sweep_le _ _, fun rev => h (Subset.antisymm rev (sweep_le _ _))⟩
  obtain ⟨x,hx,hn⟩ := (ssubset_iff_of_subset (sweep_le _ _)).mp hs
  apply card_lt_card
  exact ⟨sdiff_subset_sdiff Subset.rfl (sweep_le C s),
    fun rev => (mem_sdiff.mp (rev (mem_sdiff.mpr ⟨(sweep_mem hx).resolve_left hn, hn⟩))).2 hx⟩

/-- The second projection counts completed sweeps, including the last
unsuccessful pass if the process stops before exhausting its fuel. -/
def flood (C : List (Clause V)) : ℕ → Finset (Lit V) → Finset (Lit V) × ℕ
  | 0,s => (s,0)
  | k+1,s =>
    let t := sweep C s
    if t = s then (s,1) else
      let y := flood C k t
      (y.1,y.2+1)

theorem flood_spec (k : ℕ) (hb : (pool C \ s).card ≤ k) :
    let y := flood C k s
    s ⊆ y.1 ∧ Closed C y.1 ∧ (∀ f, Sat C f → Agrees f s → Agrees f y.1) ∧ y.2 ≤ k := by
  induction k generalizing s with
  | zero =>
    have hp : pool C ⊆ s := sdiff_eq_empty_iff_subset.mp
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero hb))
    exact ⟨Subset.rfl,fun _ hx => ⟨fun _ => hp (pool_right hx),fun _ => hp (pool_left hx)⟩,
      fun _ _ h => h,le_rfl⟩
  | succ k ih =>
    dsimp only [flood]
    split
    · next he =>
      refine ⟨Subset.rfl,?_,fun _ _ h => h,by omega⟩
      intro c hc
      have hs := sweep_links (s := s) hc
      rw [he] at hs
      exact hs
    · next hn =>
      have hd := decrease hn
      obtain ⟨hsub,hcl,ha,hct⟩ := ih (s := sweep C s) (by omega)
      exact ⟨(sweep_le C s).trans hsub,hcl,
        fun f hf h => ha f hf (sweep_agrees hf h),Nat.succ_le_succ hct⟩

end UMP.TwoSat
