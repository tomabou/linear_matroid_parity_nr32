import UMP.ReserveLayer
import UMP.CertifiedWalk

/-!
# Restricted search using retained original labels

The generic Exact interface quantifies over arbitrary states, even dependent
ones. The guarded extension is only used in proofs. On all actual passes of
positive index, direct needs no test of independence or blockage of its input.
-/

namespace UMP.Reserve
open Dictionary Cover Batch Layers Candidates
open scoped symmDiff

variable {F : Type} [Field F] [DecidableEq F] {r n a : ℕ} {A : PairMatrix F r n}
    {s t : Selection n}

def direct (A : PairMatrix F r n) : Search n :=
  fun u v d =>
    if d = 2*(d/2)+1 then
      (layer (Blocks.table A v) (u ∆ v) (d/2)).find? (rankTest A)
    else none

def extend (A : PairMatrix F r n) : Search n := fun u v d =>
  if rankTest A v && blocked (Blocks.table A v) then direct A u v d
  else Layers.seek A u v d

theorem extend_exact (A : PairMatrix F r n) : Exact A (extend A) := by
  intro u v d
  unfold extend
  by_cases ok : (rankTest A v && blocked (Blocks.table A v)) = true
  · rw [ite_eq_left ok]
    obtain ⟨hi,hb⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨h,he⟩ := Certified.table_spec (rankTest_iff.mp hi)
    rw [he] at hb
    rw [direct,he]
    by_cases hd : d = 2*(d/2)+1
    · rw [ite_eq_left hd]
      cases e : (layer (fundamental h) (u ∆ v) (d/2)).find? (rankTest A) with
      | none =>
        rintro t ⟨len,disj,ht,hc⟩
        obtain ⟨w,hw,gw⟩ := covers h ((blocked_iff h).mp hb)
          (mem_restricted.mpr ⟨hc,len.trans hd,disj⟩) ht
        exact List.find?_eq_none.mp e w hw (rankTest_iff.mpr gw)
      | some w =>
        obtain ⟨hc,len,disj⟩ :=
          mem_restricted.mp (subset _ _ _ _ (List.mem_of_find?_eq_some e))
        exact ⟨len.trans hd.symm,disj,rankTest_iff.mp (List.find?_some e),hc⟩
    · rw [ite_eq_right hd]
      intro t ht
      have := ht.2.2.length
      have := ht.1
      omega
  · rw [ite_eq_right ok]
    exact Layers.seek_exact A u v d

omit [DecidableEq F] in
theorem ready_blocked (ha : 1 ≤ a) (hs : Ready A a s) : Three.Blocked A s := by
  intro j hj ok
  obtain ⟨hh,he⟩ := UnitPhase.accepted hj ok
  have := hs.2 _ hh.1
  omega

theorem loop_eq (ha : 1 ≤ a) (hs : Ready A a s) (u : Selection n) (f : ℕ) :
    loop (direct A) u (2*a+1) f s = loop (extend A) u (2*a+1) f s := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    have he : direct A u s (2*a+1) = extend A u s (2*a+1) := by
      obtain ⟨h,hM⟩ := Certified.table_spec hs.1
      have hb : blocked (Blocks.table A s) = true := by
        rw [hM]; exact (blocked_iff h).mpr (ready_blocked ha hs)
      simp only [extend,rankTest_iff.mpr hs.1,hb,Bool.and_self,ite_true]
    rw [loop,loop,he]
    have hh := extend_exact A u s (2*a+1)
    cases e : extend A u s (2*a+1) with
    | none => rfl
    | some v =>
      rw [e] at hh
      change Eligible A u s (2*a+1) v at hh
      have hshort : Shortest A s v := ⟨hh.2.2,fun _ h => hh.1.le.trans (hs.2 _ h)⟩
      have hv : Ready A a v :=
        ⟨hh.2.2.1, fun _ g => hh.1.ge.trans (nondecreasing hs.1 hshort g)⟩
      simp only [ih hv]

theorem segment (ha : 1 ≤ a) (hs : Ready A a s) :
    Segment A s (a+1) (pass r (direct A) a s) ∧
    distance s (pass r (direct A) a s).2 = (pass r (direct A) a s).1.length * (2*a+1) := by
  unfold pass
  rw [loop_eq ha hs]
  exact pass_spec (extend_exact A) hs

end UMP.Reserve
