import UMP.HIPathTurn
import UMP.HIHitPrefix

/-! # Two paths at a cross-root contact -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] [Fintype V] [DecidableEq F]
  {c : Config V} {s t : State V F} {k h i j : ℕ} {x y z u g : V} {f : Fork V}
  {P : State V F → Prop} {A : V → V → F}

theorem Walk.different {p q : List V} (a : Walk s p) (d : Walk s q) (nd : q.Nodup)
    (core : c.Core s) (orig : Origins s) (heads : p.head? ≠ q.head?) :
    ∀ u ∈ p, u ∉ q := by
  cases p with
  | nil => simp
  | cons x p =>
    have root := a.root _ _ rfl
    have miss : s.block x ∉ q := by
      rw [root.1]
      cases q with
      | nil => simp
      | cons y q =>
        intro mem
        rcases List.mem_cons.mp mem with e|h
        · exact heads (by simp [e])
        · have := orig.tail core d.chain nd x h
          simp [root.2.2] at this
    intro u hu m
    rcases List.mem_cons.mp hu with e|h
    · exact miss (e ▸ d.closed m |>.1)
    · exact d.misses a.chain miss u h (d.closed m).1

end UMP.HI.Config

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_paths (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    let p := t.path x ++ t.path y
    p.Nodup ∧ Path.At c.real p (2*j+1) ∧
      ∀ w b, c.Weights w b → (p.map w).sum = b := by
  intro c p
  obtain ⟨_,_,_,_,_,result⟩ := metered_input hs bound k
  rw [hit] at result
  change c.model.Hit (c.Context (c.History (chartAt A s N))) t j x y at result
  obtain ⟨ctx,_,edge,_,diff,h,i,q,l,xs,ys,_,_,_,_,sum,_⟩ := result
  have core := history_core _ ctx
  obtain ⟨forest,orig⟩ := ctx.2.2
  obtain ⟨lx,ex⟩ := core.ord.slots _ _ _ xs
  obtain ⟨ly,ey⟩ := core.ord.slots _ _ _ ys
  refine ⟨?_,?_,?_⟩
  · refine List.nodup_append.mpr ⟨forest.simple _ lx,forest.simple _ ly,?_⟩
    have heads : (t.path x).head? ≠ (t.path y).head? := by
      simpa [Config.model,Config.interface] using diff
    intro u hu v hv eq
    subst v
    exact (forest.walks.path _ lx).different (forest.walks.path _ ly)
      (forest.simple _ ly) core orig heads _ hu hv
  · have hx : Path.At c.real (t.path x) h := ex ▸ core.mass _ lx
    have hy : Path.At c.real (t.path y) q := ey ▸ core.mass _ ly
    unfold Path.At at *
    rw [Path.mass_append,hx,hy,← Nat.mul_add,sum]
  · intro w b weights
    obtain ⟨m,tr⟩ := ctx.1.2.2.2
    have bal := (seed (N := N) (Blocks.table A s)).traceBalance
      (setup_bank bound) weights tr
    simp only [p,List.map_append,List.sum_append,bal _ lx,bal _ ly]
    exact price_flip (core.bi.flip (edge_iff.mp edge))

end UMP.HI.Reverse
