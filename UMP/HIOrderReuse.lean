import UMP.HIOrderUpdate

/-! # Retaining the lower rank bound when the old bud is reused -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t w : State V F} {k h i j : ℕ} {x y z b : V} {f : Fork V}

theorem BlockOrder.arriving (a : c.BlockOrder s) (core : c.Core s) (tab : Maintained t)
    (r : c.Route s x y f) (kh : k < h) (hh : h ≤ 2*k+1)
    (ly : s.labeled y = true) (ey : c.height s y = 2*k+1-h)
    (edge : c.model.edge s x y = true)
    (high : Path.At c.real (w.path x) h) (low : Path.At c.real (w.path y) (2*k+1-h))
    (keep : c.KeepsRanks s t) (stable : ∀ u, s.labeled u = true → c.height t u = c.height s u)
    (prev : ∀ u, s.labeled u = true → t.labeled u = true)
    (hz : s.known z = true) (lab : t.labeled z = true)
    (lb : s.labeled b = true) (bound : c.rank s b ≤ c.floorRank s z)
    (fresh : s.labeled z = false → arrivals s f z ∧
      split c.real (w.path (chosen f x y z)) z (c.height s (s.parent z)) ∧
      t.path z = w.armsPath f x y z) : c.rank t b ≤ c.rank t z := by
  cases seen : s.labeled z with
  | true => exact keep _ _ lb seen (bound.trans (a.label _ seen))
  | false =>
    obtain ⟨arr,pre,path⟩ := fresh seen
    have lp := core.ord.pred z hz
    have lt := r.above core kh hh ly ey edge arr high low pre path (stable _ lp)
    exact (keep _ _ lb lp (bound.trans (a.parent _))).trans
      (rank_lower tab.budget (prev _ lp) lab lt)

theorem BlockOrder.reuse (a : c.BlockOrder s) (loc : c.Local s) (p : Forest s)
    (old : Origins s) (r : c.Route s x y f) (found : s.fork x y = some f)
    (diff : f.left ≠ f.right) (kh : k < h) (hh : h ≤ 2*k+1)
    (high : c.model.vl s h i = some x) (low : c.model.vl s (2*k+1-h) j = some y)
    (edge : c.model.edge s x y = true)
    (tab : Maintained (c.reuse s k x y f)) (orig : Origins (c.reuse s k x y f)) :
    c.BlockOrder (c.reuse s k x y f) := by
  let t := c.reuse s k x y f
  have tr := p.tracked
  have entry := p.walks.entry p.simple tr.dormant tr.names found
  have bud := tr.names.inherit_of_entry tr.exits tr.dormant p.simple found diff r.known entry
  have reg := bud.register c k x y
  have stable (u : V) (l : s.labeled u = true) :
      c.height t u = c.height s u ∧ t.pos u = s.pos u := by
    obtain ⟨path,pos⟩ := State.install_old (c := c) (paths := s.armsPath f x y)
      (ret := none) (State.old_batch (c := c) (f := f) l)
    exact ⟨congrArg (Path.level c.real) path,pos⟩
  have keep : c.KeepsRanks s t := by
    intro u v lu lv le
    rw [rank_le (tab.budget _ (reg.keep u lu)).le (tab.budget _ (reg.keep v lv)).le,
      (stable u lu).1,(stable v lv).1,(stable u lu).2,(stable v lv).2]
    exact (rank_le (loc.budget _ lu).le (loc.budget _ lv).le).mp le
  obtain ⟨lx,ex⟩ := loc.ord.slots _ _ _ high
  obtain ⟨ly,ey⟩ := loc.ord.slots _ _ _ low
  apply a.register loc tab orig reg keep (fun _ _ => ⟨rfl,rfl⟩)
  intro z ins _
  have hz := r.known _ ins
  have lb := loc.ord.pred _ bud.pending.1
  have bound := a.shared loc.toCore p old lx ly found ins
  rw [floorRank,bud.name] at bound
  rw [FloorOK,floorRank,reg.rewrite ins]
  refine ⟨keep _ _ lb (loc.ord.pred _ hz) (bound.trans (a.parent _)),?_⟩
  intro lab
  have top : Path.At c.real (s.path x) h := ex ▸ loc.mass _ lx
  have bot : Path.At c.real (s.path y) (2*k+1-h) := ey ▸ loc.mass _ ly
  apply a.arriving loc.toCore tab r kh hh ly ey edge top bot keep (fun u l => (stable u l).1)
    reg.keep hz lab lb bound
  intro miss
  have mem : z ∈ s.batch c f := by
    change (s.labeled z || (s.batch c f).contains z) = true at lab
    simpa [miss] using lab
  have arr : arrivals s f z := State.batch_mem.mp mem
  exact ⟨arr,r.before arr,
    (State.install_new (c := c) (paths := s.armsPath f x y) (ret := none) mem).1⟩

end UMP.HI.Config
