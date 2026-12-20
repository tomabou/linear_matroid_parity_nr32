import UMP.HIPlainParent

/-! # Eliminating a putative residual set on a plain contact -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
    {c : Config V} {s t : State V F} {k m : ℕ} {x y z u : V} {f : Fork V}
    {P : State V F → Prop} {A : V → V → F}

open Finset
theorem PlainHit.empty (a : c.PlainHit s k x y) {S : Finset V}
    (sub : ∀ z ∈ S, zone s x y z)
    (closed : ∀ z ∈ S, ∀ u, zone s x y u → Adj s.A u z →
      ∃ w ∈ S, w ≠ z ∧ Adj s.A u w) : S = ∅ := by
  have lab (v) (hv : v ∈ S) : s.labeled v = true := by
    by_contra! fail
    let D := S.filter (fun z => s.labeled z = false)
    have non : D.Nonempty := ⟨v,mem_filter.mpr ⟨hv,Bool.eq_false_iff.mpr fail⟩⟩
    obtain ⟨z,hz,least⟩ := D.exists_min_image (fun w => c.rank s (s.parent w)) non
    obtain ⟨mem,lz⟩ := mem_filter.mp hz
    obtain ⟨pz,_,mp,_⟩ := a.parent (sub _ mem) lz
    obtain ⟨w,hw,diff,e⟩ := closed _ mem _ mp (a.entry.edge _ pz).symm
    obtain ⟨lw,lt⟩ := a.smaller (sub _ mem) (sub _ hw) lz diff e
    exact lt.not_ge (least w (mem_filter.mpr ⟨hw,lw⟩))
  by_contra ne
  obtain ⟨v,hv,greatest⟩ := S.exists_max_image (c.rank s) (nonempty_iff_ne_empty.mpr ne)
  have lv := lab _ hv
  have diff : x ≠ y := fun e => a.core.bi.flip a.edge (congrArg c.base e)
  by_cases nx : v = x
  · subst v
    have my : zone s x y y := .inr (a.last_mem a.ly)
    obtain ⟨w,hw,ne,e⟩ := closed _ hv _ my a.edge.symm
    exact (a.ends a.ly (lab _ hw) my (sub _ hw) e).elim
      (fun b => diff b.1.symm) (fun b => ne b.2)
  by_cases ny : v = y
  · subst v
    have mx : zone s x y x := .inl (a.last_mem a.lx)
    obtain ⟨w,hw,ne,e⟩ := closed _ hv _ mx a.edge
    exact (a.ends a.lx (lab _ hw) mx (sub _ hw) e).elim
      (fun b => ne b.2) (fun b => diff b.1)
  have child : ∃ z, zone s x y z ∧ Pending s z ∧ s.parent z = v := by
    rcases sub _ hv with h|h
    · obtain ⟨z,m,p,e⟩ := (a.plain.child a.lx h lv nx).2.2
      exact ⟨z,.inl m,p,e⟩
    · obtain ⟨z,m,p,e⟩ := (a.plain.child a.ly h lv ny).2.2
      exact ⟨z,.inr m,p,e⟩
  obtain ⟨z,m,p,par⟩ := child
  have edge := a.entry.edge _ p
  rw [par] at edge
  obtain ⟨w,hw,dw,e⟩ := closed _ hv _ m edge
  have le : c.rank s (s.parent z) ≤ c.rank s w := a.core.ord.so1 _ _ p.1 (lab _ hw) e
  rw [par] at le
  exact dw (a.core.ord.unique _ _ (lab _ hw) lv (le_antisymm (greatest w hw) le))

end UMP.HI.Config
