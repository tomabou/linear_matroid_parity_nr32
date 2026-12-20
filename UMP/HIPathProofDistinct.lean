import UMP.HIPathProofAvoid

/-! # Every dummy tip on the contact path has a matched neighbor other than its bud -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] {s : State V F} {p : List V}

def skipDiagonal (s : State V F) (i j : V) :=
  if (i,j) ∈ s.dummy ∨ (j,i) ∈ s.dummy then 0 else s.A i j

theorem Coupled.combine (h : Coupled s.A p) (a : Coupled (maskPath s).A p) :
    Coupled (skipDiagonal s) p := by
  induction h with
  | nil => exact .nil
  | cons e _ ih =>
    cases a with
    | cons g b =>
      obtain ⟨l,r⟩ := clean_iff.mp g
      apply Coupled.cons _ (ih b)
      simpa [Adj,skipDiagonal,l,r] using e

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}
open Frozen

theorem hit_off_diagonal (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    HasCover (skipDiagonal t) (t.path x ++ t.path y).toFinset := by
  have nd := (hit_paths hs bound hit).1
  have full : (t.path x ++ (t.path y).reverse).Nodup := by
    obtain ⟨a,b,d⟩ := List.nodup_append.mp nd
    exact List.nodup_append.mpr ⟨a,by simpa using b,
      fun i hi l hl => d i hi l (List.mem_reverse.mp hl)⟩
  simpa using path_cover ((hit_coupled hs bound hit).combine (hit_avoid hs bound hit)) full

theorem hit_path_matches (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    ∃ M : Finset (Vertex n r (N+1) × Vertex n r (N+1)),
      Frozen.Matches (t.path x ++ t.path y).toFinset M ∧
        ∀ e ∈ M, t.A e.1 e.2 ≠ 0 ∧ e ∉ t.dummy ∧ e.swap ∉ t.dummy := by
  obtain ⟨M,c,h⟩ := hit_off_diagonal hs bound hit
  refine ⟨M,c,?_⟩
  rintro ⟨u,v⟩ m
  have e := (h _ m).1
  simp only [skipDiagonal] at e
  split at e
  · contradiction
  · next no => exact ⟨e,not_or.mp no⟩

theorem hit_off_neighbor (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    ∀ u ∈ t.path x ++ t.path y, ∃ w ∈ t.path x ++ t.path y,
      Adj t.A u w ∧ (u,w) ∉ t.dummy ∧ (w,u) ∉ t.dummy := by
  obtain ⟨M,c,h⟩ := hit_off_diagonal hs bound hit
  intro u mem
  have one : degree M u = 1 := by
    rw [c]
    exact ite_eq_left (List.mem_toFinset.mpr mem)
  have exists_edge : ∃ e ∈ M, u = e.1 ∨ u = e.2 := by
    by_contra! absent
    have zero : degree M u = 0 := sum_eq_zero fun e he => by
      simp [(absent e he).1,(absent e he).2]
    exact zero_ne_one (zero.symm.trans one)
  obtain ⟨⟨a,b⟩,he,inc⟩ := exists_edge
  obtain ⟨nz,ha,hb⟩ := h _ he
  change skipDiagonal t a b ≠ 0 at nz
  unfold skipDiagonal at nz
  split at nz
  · contradiction
  · next no =>
    obtain ⟨l,r⟩ := not_or.mp no
    change u = a ∨ u = b at inc
    rcases inc with rfl|rfl
    · exact ⟨_,List.mem_toFinset.mp hb,.inl nz,l,r⟩
    · exact ⟨_,List.mem_toFinset.mp ha,.inr nz,r,l⟩

theorem hit_neighbor (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    ∀ u ∈ t.path x ++ t.path y, ∃ w ∈ t.path x ++ t.path y, Adj t.A u w := by
  intro u mem
  obtain ⟨w,h,e,_⟩ := hit_off_neighbor hs bound hit u mem
  exact ⟨w,h,e⟩

theorem hit_dummy_neighbor (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    ∀ e ∈ t.dummy, e.1 ∈ t.path x ++ t.path y →
      ∃ w ∈ t.path x ++ t.path y, w ≠ e.2 ∧ Adj t.A e.1 w := by
  rintro ⟨u,v⟩ m mem
  obtain ⟨w,h,e,l,_⟩ := hit_off_neighbor hs bound hit u mem
  exact ⟨w,h,fun eq => l (by rw [eq]; exact m),e⟩

end UMP.HI.Reverse
