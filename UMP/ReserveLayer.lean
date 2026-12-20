import UMP.ReserveComplete
import UMP.Search
import UMP.CoverVerify

/-!
# Shortlists for every deletion set in a restricted odd layer

The layer contains only a subset of the old candidates. It need not
preserve the first success, but preserves existence and each possible
choice of deleted labels.
-/

namespace UMP.Reserve
open Dictionary Augment Cover Finset Candidates Module Submodule

variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ} {A : PairMatrix F r n}
  {s x b t : Selection n} {Z : Finset (Fin r)}

def incoming (M : Three.Data s Z F) (b : Selection n) (a : ℕ) (x : Selection n) :=
  if hx : x ⊆ s then
    (picks (pool M hx (sᶜ \ b)) (a+1)).map (fun z => (s \ x) ∪ z)
  else []

def layer (M : Three.Data s Z F) (b : Selection n) (a : ℕ) :=
  (picks (s \ b) a).flatMap (incoming M b a)

theorem subset (M : Three.Data s Z F) (b : Selection n) (a : ℕ) (t : Selection n)
    (ht : t ∈ layer M b a) : t ∈ restricted b s a := by
  obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp ht
  have hv := (mem_picks.mp hx).1.trans sdiff_subset
  rw [incoming,dite_eq_left hv] at hm
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hy,hc⟩ := mem_picks.mp hy
  have he := hy.trans (pool_sub _ _ _)
  exact List.mem_map.mpr ⟨(x,y),List.mem_product.mpr ⟨hx,mem_picks.mpr ⟨he,hc⟩⟩,rfl⟩

theorem covers (h : Completed A s Z) (hb : Three.Blocked A s)
    {a : ℕ} (ht : t ∈ restricted b s a) (hi : Independent A t) :
    ∃ v ∈ layer (fundamental h) b a, Independent A v := by
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hx,hy⟩ := List.mem_product.mp hp
  obtain ⟨hxs,hxc⟩ := mem_picks.mp hx
  obtain ⟨hyu,hyc⟩ := mem_picks.mp hy
  have hs := hxs.trans sdiff_subset
  obtain ⟨z,hz,hzc,hzi⟩ := replace_all h hs hb
    (fun _ h => mem_compl.mp (mem_sdiff.mp h).1) hyu (by omega) hi
  refine ⟨_,List.mem_flatMap.mpr ⟨x,hx,?_⟩,hzi⟩
  rw [incoming,dite_eq_left hs]
  exact List.mem_map.mpr ⟨z,mem_picks.mpr ⟨hz,by omega⟩,rfl⟩

def width (q a : ℕ) := (q^(2*a)-1)*(2*a+2)

theorem count [Fintype F] (M : Three.Data s Z F) (b : Selection n) (a : ℕ) :
    (layer M b a).length ≤
      (s \ b).card.choose a *
      (min (sᶜ \ b).card (width (Fintype.card F) a)).choose (a+1) := by
  let xs := picks (s \ b) a
  let N := (min (sᶜ \ b).card (width (Fintype.card F) a)).choose (a+1)
  have each : ∀ x ∈ xs, (incoming M b a x).length ≤ N := by
    intro x hx
    obtain ⟨hs,hc⟩ := mem_picks.mp hx
    rw [incoming,dite_eq_left (hs.trans sdiff_subset),List.length_map,length_picks]
    have hp := short M (hs.trans sdiff_subset) (sᶜ \ b)
    rw [hc] at hp
    exact Nat.choose_le_choose _ (le_min (card_le_card (pool_sub _ _ _)) hp)
  rw [← length_picks,layer]
  change (xs.flatMap _).length ≤ xs.length * N
  clear_value xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ N]
    exact Nat.add_le_add (each x (by simp))
      (ih fun y hy => each y (List.mem_cons_of_mem _ hy))

def blocked (M : Three.Data s Z F) :=
  (List.finRange n).all (fun j =>
    decide (j ∈ s) || (Root.scan (Z.attach.sort (· ≤ ·))
      (fun z => M (.inr z) (j,false)) (fun z => M (.inr z) (j,true)) id).isNone)

theorem blocked_iff (h : Completed A s Z) :
    blocked (fundamental h) = true ↔ Three.Blocked A s := by
  have each (j : Fin n) (hj : j ∉ s) :
      (Root.scan (Z.attach.sort (· ≤ ·)) (UnitPhase.residual h j false)
        (UnitPhase.residual h j true) id).isNone = true ↔ ¬Independent A (insert j s) := by
    rw [UnitPhase.unit_minor h hj]
    have spec := Root.scan_spec (Z.attach.sort (· ≤ ·)) (by intro; simp)
      (UnitPhase.residual h j false) (UnitPhase.residual h j true) id
    cases he : Root.scan (Z.attach.sort (· ≤ ·)) (UnitPhase.residual h j false)
      (UnitPhase.residual h j true) id with
    | none =>
      rw [he] at spec
      refine ⟨fun _ hxy => ?_,fun _ => rfl⟩
      obtain ⟨x,y,hc⟩ := hxy
      exact spec ⟨x,y,hc,fun h => hc (by change x = y at h; subst y; rfl)⟩
    | some p =>
      obtain ⟨x,y⟩ := p
      rw [he] at spec
      exact ⟨fun h => by contradiction,fun hn => (hn ⟨x,y,spec.1⟩).elim⟩
  simp only [blocked,List.all_eq_true,List.mem_finRange,Bool.or_eq_true,
    decide_eq_true_eq,forall_true_left]
  constructor
  · intro p j hj; exact (each j hj).mp ((p j).resolve_left hj)
  · intro hb j
    by_cases hj : j ∈ s
    · exact Or.inl hj
    exact Or.inr ((each j hj).mpr (hb j hj))

end UMP.Reserve
