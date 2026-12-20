import UMP.HIStamp

/-!
# Evolution of endpoint stamps under a single HI operation

The first common cut of a closed pair cannot change. A merger labels
a formerly open upper vertex at the complement of its predecessor.
Outside the merger, Step 3 may replace this predecessor by a tip of
the same level.
-/

namespace UMP.HI.Model.Frame
open Frozen Finset

variable {V F : Type} {f g : Frame V F} {x y : V} {H K : Finset V} {c k : ℕ}

structure Change (f g : Frame V F) (k : ℕ) (H : Finset V) : Prop where
  edit : (H = ∅ ∧ g.cuts = f.cuts ∧ g.tick = f.tick) ∨
    (f.Enlarge H ∧ (∀ K, K ∈ g.cuts ↔ K = H ∨ K ∈ f.cuts) ∧
      g.tick H = k ∧ ∀ K ∈ f.cuts, g.tick K = f.tick K)
  stable : ∀ x, f.o.labeled x → g.o.labeled x ∧ g.o.level x = f.o.level x
  label_inside : ∀ x ∈ H, g.o.labeled x
  grant : ∀ y ∈ H, f.o.known y → ¬f.o.labeled y →
    f.o.level (f.o.parent y) ≤ k ∧ g.o.level y = 2*k+1-f.o.level (f.o.parent y)
  wait : ∀ y ∉ H, f.o.known y → ¬f.o.labeled y →
    g.o.known y ∧ ¬g.o.labeled y ∧
      g.o.level (g.o.parent y) = f.o.level (f.o.parent y)

namespace Change

variable (u : Change f g k H)
include u

theorem cases_cut (hK : K ∈ g.cuts) : K = H ∧ H.Nonempty ∨ K ∈ f.cuts := by
  rcases u.edit with ⟨_,e,_⟩|⟨a,e,_⟩
  · exact .inr (e ▸ hK)
  · exact ((e _).mp hK).imp_left (fun h => ⟨h,a.inhabited⟩)

theorem keep_cut (hK : K ∈ f.cuts) : K ∈ g.cuts ∧ g.tick K = f.tick K := by
  rcases u.edit with ⟨_,e,t⟩|⟨_,e,_,t⟩
  · exact ⟨e.symm ▸ hK,by rw [t]⟩
  · exact ⟨(e _).mpr (.inr hK),t K hK⟩

theorem keep_first (first : f.First x y K) : g.First x y K := by
  refine ⟨(u.keep_cut first.1).1,first.2.1,first.2.2.1,?_⟩
  intro L hL hx hy
  rcases u.edit with ⟨_,e,_⟩|⟨a,e,_⟩
  · exact first.2.2.2 _ (e ▸ hL) hx hy
  rcases (e _).mp hL with rfl|old
  · exact a.whole K first.1 _ first.2.1 hx
  · exact first.2.2.2 _ old hx hy

theorem new_first (out : f.Outside x y) (hx : x ∈ H) (hy : y ∈ H) :
    g.First x y H ∧ g.tick H = k := by
  rcases u.edit with ⟨rfl,_⟩|⟨_,e,t,_⟩
  · exact (notMem_empty x hx).elim
  refine ⟨⟨(e _).mpr (.inl rfl),hx,hy,?_⟩,t⟩
  intro K hK xk yk
  rcases (e _).mp hK with rfl|old
  · exact Subset.rfl
  · exact (out _ old ⟨xk,yk⟩).elim

theorem keep_outside (out : f.Outside x y) (hy : y ∉ H) : g.Outside x y := by
  intro K hK both
  rcases u.cases_cut hK with ⟨rfl,_⟩|old
  · exact hy both.2
  · exact out _ old both

theorem pair (p : f.Pair c x y) (both : y ∈ H → x ∈ H) : g.Pair c x y := by
  obtain ⟨l,h⟩ := p
  obtain ⟨lx,ex⟩ := u.stable _ l
  refine ⟨lx,?_⟩
  rcases h with ⟨out,known,un,ep⟩|⟨ly,K,first,a,hx,hy⟩
  · by_cases yH : y ∈ H
    · obtain ⟨first,tk⟩ := u.new_first out (both yH) yH
      obtain ⟨le,eq⟩ := u.grant _ yH known un
      exact .inr ⟨u.label_inside _ yH,H,first,f.o.level (f.o.parent y),ex.trans ep,by omega⟩
    · obtain ⟨kg,ng,hp⟩ := u.wait _ yH known un
      exact .inl ⟨u.keep_outside out yH,kg,ng,by rw [ex,hp,ep]⟩
  · obtain ⟨lg,ey⟩ := u.stable _ ly
    exact .inr ⟨lg,K,u.keep_first first,a,ex.trans hx,by rw [ey,(u.keep_cut first.1).2,hy]⟩

end Change

/-- The ordinary lower assignment and the degenerate immediate merger. -/
inductive Arrival (g : Frame V F) (k : ℕ) (H : Finset V) (x y : V) : Prop where
  | lower (out : y ∉ H) (l : g.o.labeled x) (lev : g.o.level x = k+1)
      (known : g.o.known y) (un : ¬g.o.labeled y) (pred : g.o.level (g.o.parent y) = k)
  | immediate (hx : x ∈ H) (hy : y ∈ H) (lx : g.o.level x = k+1) (ly : g.o.level y = k+1)

theorem Arrival.pair (a : Arrival g k H x y) (u : Change f g k H) (out : f.Outside x y) :
    g.Pair 1 x y := by
  cases a with
  | lower hy l e known un pred =>
    exact ⟨l,.inl ⟨u.keep_outside out hy,known,un,by rw [e,pred]⟩⟩
  | immediate hx hy lx ly =>
    obtain ⟨first,tk⟩ := u.new_first out hx hy
    exact ⟨u.label_inside _ hx,.inr ⟨u.label_inside _ hy,H,first,k,lx,by omega⟩⟩

def Discover (g : Frame V F) (k : ℕ) (H : Finset V) (x y : V) :=
  (g.Blank x ∧ g.Blank y ∧ y ∉ H) ∨ Arrival g k H x y ∨ Arrival g k H y x

theorem Change.real (u : Change f g k H) (p : f.Real x y) (both : x ∈ H ↔ y ∈ H)
    (fresh : f.Blank x → f.Blank y → Discover g k H x y) : g.Real x y := by
  rcases p with ⟨bx,by',out⟩|p|p
  · rcases fresh bx by' with ⟨a,b,n⟩|a|a
    · exact .inl ⟨a,b,u.keep_outside out n⟩
    · exact .inr (.inl (a.pair u out))
    · exact .inr (.inr (a.pair u out.swap))
  · exact .inr (.inl (u.pair p both.mpr))
  · exact .inr (.inr (u.pair p both.mp))

end UMP.HI.Model.Frame
