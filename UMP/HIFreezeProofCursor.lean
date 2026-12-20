import UMP.HIFreezeProofJoined
import UMP.HIDirtyExit

/-!
# Chronology of tight inter-block contacts

Keep the slot order at the hit, including the two tie breakers. A tight
edge to a waiting vertex can only come from its parent or from a vertex
strictly later at the same height. Two old endpoints form a frontier
contact at or after the returned cursor.
-/

namespace UMP.HI.Config
open Frozen Model

variable {V F : Type} [Field F] [DecidableEq V] [Fintype V] [DecidableEq F]
    {s : State V F} {c : Config V} {k : ℕ} {x y u v : V}

/-- The labeled endpoint is the parent or a later vertex of its height. -/
def WaitingEdge (c : Config V) (s : State V F) (u v : V) : Prop :=
  Pending s v ∧ s.labeled u = true ∧ c.height s (s.parent v) = c.height s u ∧
    (s.parent v = u ∨ c.rank s (s.parent v) < c.rank s u)

/-- Slots are compared in scan order. Their identities are those of this
same table, so equality of all three indices forces the returned pair. -/
def FrontierEdge (c : Config V) (s : State V F) (k : ℕ) (x y u v : V) : Prop :=
  s.labeled u = true ∧ s.labeled v = true ∧
  c.height s u + c.height s v = 2*k+1 ∧ k < c.height s u ∧
  ∃ i j a b, c.model.vl s (c.height s x) i = some x ∧ c.model.vl s (c.height s y) j = some y ∧
    c.model.vl s (c.height s u) a = some u ∧ c.model.vl s (c.height s v) b = some v ∧
    ((x = u ∧ y = v) ∨ c.height s x < c.height s u ∨
      (c.height s x = c.height s u ∧ (i < a ∨ (i = a ∧ j < b))))

def Chronological (c : Config V) (s : State V F) (k : ℕ) (x y u v : V) : Prop :=
  c.WaitingEdge s u v ∨ c.WaitingEdge s v u ∨
    c.FrontierEdge s k x y u v ∨ c.FrontierEdge s k x y v u

namespace OuterHit
variable (a : c.OuterHit s k x y)
include a

theorem waitingEdge (lu : s.labeled u = true) (pv : Pending s v)
    (adj : Adj s.A u v) (eq : c.height s u + (2*(k:ℤ)+1-c.height s (s.parent v)) = 2*(k:ℤ)+1) :
    c.WaitingEdge s u v := by
  have le : c.rank s (s.parent v) ≤ c.rank s u := a.core.ord.so1 v u pv.1 lu adj.symm
  exact ⟨pv,lu,by omega,le.eq_or_lt.imp_left (a.core.ord.unique _ _ (a.core.ord.pred _ pv.1) lu)⟩

theorem frontierEdge (cursor : c.model.ContactCursor s k x y)
    (lu : s.labeled u = true) (lv : s.labeled v = true)
    (adj : Adj s.A u v) (sep : s.block u ≠ s.block v)
    (sum : c.height s u + c.height s v = 2*k+1) (ge : c.height s v ≤ c.height s u) :
    c.FrontierEdge s k x y u v := by
  obtain ⟨h,i,j,_,_,sx,sy,cur⟩ := cursor
  have ex : c.height s x = h := (a.core.ord.slots _ _ _ sx).2
  have ey : c.height s y = 2*k+1-h := (a.core.ord.slots _ _ _ sy).2
  obtain ⟨p,hp⟩ := (a.active u lu).resolve_right fun z => sep (z _ adj)
  obtain ⟨q,hq⟩ := (a.active v lv).resolve_right fun z => sep.symm (z _ adj.symm)
  obtain ⟨r,hr⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨b,hb⟩ := List.mem_iff_getElem?.mp hq
  have ep : c.height s u = p := (a.core.ord.slots _ _ _ hr).2
  have eq : c.height s v = q := (a.core.ord.slots _ _ _ hb).2
  refine ⟨lu,lv,sum,by omega,i,j,r,b,by rwa [ex],by rwa [ey],by rw [ep]; exact hr,
    by rw [eq]; exact hb,?_⟩
  have edge : c.model.Edge s p r q b :=
    ⟨by omega,u,v,hr,hb,edge_iff.mpr adj,bne_iff_ne.mpr sep⟩
  rcases cur p r q b edge (by omega) with lt|⟨eqh,lt|⟨eqi,le⟩⟩
  · exact .inr (.inl (by omega))
  · exact .inr (.inr ⟨by omega,.inl lt⟩)
  rcases le.eq_or_lt with eqj|lt
  · have eql : 2*k+1-h = q := by omega
    rw [eqh,eqi] at sx
    rw [eql,eqj] at sy
    exact .inl ⟨Option.some.inj (sx.symm.trans hr),Option.some.inj (sy.symm.trans hb)⟩
  · exact .inr (.inr ⟨by omega,.inr ⟨eqi,lt⟩⟩)

theorem chronological (cursor : c.model.ContactCursor s k x y) (facts : c.Facts k s)
    (ku : s.known u = true ∨ s.labeled u = true)
    (kv : s.known v = true ∨ s.labeled v = true)
    (adj : Adj s.A u v) (sep : s.block u ≠ s.block v)
    (tight : (c.frozen s k).positivePart.slack (u,v) = 0) :
    c.Chronological s k x y u v := by
  have outside : ∀ H ∈ (c.frozen s k).positivePart.cuts, ¬ (u ∈ H ∧ v ∈ H) :=
    fun H hH both => sep (facts.blocks.closed H (Finset.mem_filter.mp hH).1 _ both.1 _ both.2)
  unfold Chart.slack at tight
  rw [Chart.root_deadline outside] at tight
  change Status.price k (c.status s u) + Status.price k (c.status s v) - (2*(k:ℤ)+1) = 0 at tight
  cases lu : s.labeled u <;> cases lv : s.labeled v
  · have pu : Pending s u := ⟨ku.resolve_right (by simp [lu]),lu⟩
    have pv : Pending s v := ⟨kv.resolve_right (by simp [lv]),lv⟩
    have := facts.age _ pu
    have := facts.age _ pv
    simp only [status,lu,lv,pu.1,pv.1,Bool.false_eq_true,↓reduceIte,Status.price] at tight
    omega
  · have pu : Pending s u := ⟨ku.resolve_right (by simp [lu]),lu⟩
    simp only [status,lu,lv,pu.1,Bool.false_eq_true,↓reduceIte,Status.price] at tight
    exact .inr (.inl (a.waitingEdge lv pu adj.symm (by omega)))
  · have pv : Pending s v := ⟨kv.resolve_right (by simp [lv]),lv⟩
    simp only [status,lu,lv,pv.1,Bool.false_eq_true,↓reduceIte,Status.price] at tight
    exact .inl (a.waitingEdge lu pv adj (by omega))
  · simp only [status,lu,lv,↓reduceIte,Status.price] at tight
    rcases le_total (c.height s v) (c.height s u) with ge|ge
    · exact .inr (.inr (.inl (a.frontierEdge cursor lu lv adj sep (by omega) ge)))
    · exact .inr (.inr (.inr (a.frontierEdge cursor lv lu adj.symm sep.symm (by omega) ge)))

end OuterHit
end UMP.HI.Config
