import UMP.WallBandsBucket

/-! # Stable linear sorting of bounded physical indices

Each distribution uses an initialized array of lists. Iterating the
array in reverse order concatenates buckets in decreasing key order.
Within a bucket the input order is preserved.
-/
namespace UMP.UnitRadix
open HI.PhaseLink.Reduced.Static.Stream.Bands
variable {V : Type} {m : ℕ} {f g : V → ℕ} {l : List V} {x : V}

def desc (m : ℕ) (f : V → ℕ) (l : List V) :=
  let slots := Buckets.build f m l
  (List.range m).reverse.flatMap fun i => slots[i]?.getD []

theorem member (h : i < m) :
    x ∈ (Buckets.build f m l)[i]?.getD [] ↔ x ∈ l ∧ f x = i := by
  simp [Buckets.lookup _ _ _ h]

theorem perm (nd : l.Nodup) (cap : ∀ x ∈ l, f x < m) : (desc m f l).Perm l := by
  have n : (desc m f l).Nodup := by
    refine List.nodup_flatMap.mpr ⟨?_,?_⟩
    · intro i hi
      rw [Buckets.lookup _ _ _ (List.mem_range.mp (List.mem_reverse.mp hi))]
      exact nd.filter _
    · refine (List.nodup_range (n := m)).reverse.imp_of_mem ?_
      intro i j hi hj ne v u w
      rw [List.mem_reverse,List.mem_range] at hi hj
      exact ne.symm (((member hi).mp u).2.symm.trans ((member hj).mp w).2)
  apply (List.perm_ext_iff_of_nodup n nd).mpr
  intro x
  rw [desc,List.mem_flatMap]
  constructor
  · rintro ⟨i,h,u⟩
    exact ((member (List.mem_range.mp (List.mem_reverse.mp h))).mp u).1
  · intro a
    exact ⟨f x,by simp [cap x a],(member (cap x a)).mpr ⟨a,rfl⟩⟩

theorem order (f : V → ℕ) (m : ℕ) {R : V → V → Prop} (p : l.Pairwise R) :
    (desc m f l).Pairwise (fun x y => f y ≤ f x ∧ (f y = f x → R x y)) := by
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro i hi
    rw [List.mem_reverse,List.mem_range] at hi
    rw [Buckets.lookup _ _ _ hi]
    refine (p.filter _).imp_of_mem ?_
    intro x y a b r
    have u : f x = i := beq_iff_eq.mp (List.mem_filter.mp a).2
    have v : f y = i := beq_iff_eq.mp (List.mem_filter.mp b).2
    exact ⟨(v.trans u.symm).le,fun _ => r⟩
  · have q : (List.range m).reverse.Pairwise (· > ·) :=
      List.pairwise_reverse.mpr (List.sortedLT_range m).pairwise
    refine q.imp_of_mem ?_
    intro i j hi hj lt x a y b
    rw [List.mem_reverse,List.mem_range] at hi hj
    rw [((member hi).mp a).2,((member hj).mp b).2]
    exact ⟨lt.le,fun e => (lt.ne e).elim⟩

def two (m : ℕ) (f g : V → ℕ) (xs : List V) := desc m f (desc m g xs)

theorem two_spec (nd : l.Nodup) (a : ∀ x ∈ l, f x < m) (b : ∀ x ∈ l, g x < m) :
    (two m f g l).Perm l ∧
    (two m f g l).Pairwise (fun x y => toLex (f y,g y) ≤ toLex (f x,g x)) := by
  have p := perm nd b
  refine ⟨(perm (f := f) (p.symm.nodup nd) (fun x h => a x (p.mem_iff.mp h))).trans p,?_⟩
  have o := order f m (order g m nd)
  exact o.imp fun h => Prod.Lex.toLex_le_toLex'.mpr ⟨h.1,fun e => (h.2 e).1⟩

end UMP.UnitRadix
