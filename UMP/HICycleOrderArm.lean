import UMP.HIContactObstruction

/-! # Classifying the actual consecutive edges of the two arms

Pair the entries of an arm from the root. Before a pending block name
the prefix consists of the entire odd path to its parent, hence it is
the second endpoint of its edge. Every remaining pair is internal and
both its endpoints are already labeled.
-/

namespace UMP.HI.Config
open Finset
variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F] [Fintype V]
    {c : Config V} {s : State V F} {k : ℕ} {x y z u v w : V}


def Entrance (s : State V F) (x y u v : V) : Prop :=
  zone s x y v ∧ Pending s v ∧ s.parent v = u

def GateEdge (s : State V F) (x y u v : V) : Prop :=
  u = x ∧ v = y ∨ u = y ∧ v = x ∨ Entrance s x y u v ∨ Entrance s x y v u

def InsideEdge (s : State V F) (x y u v : V) : Prop :=
  s.block u = s.block v ∧ s.labeled u = true ∧ s.labeled v = true ∧
    ∃ z, (z = x ∨ z = y) ∧ ∃ p q, Coupled s.A p ∧
      s.path z = p ++ u :: v :: q

def ArmEdge (s : State V F) (x y u v : V) : Prop :=
  GateEdge s x y u v ∨ InsideEdge s x y u v ∨ InsideEdge s x y v u

omit [Fintype V] [DecidableEq V] [DecidableEq F] in
theorem ArmEdge.symm (e : ArmEdge s x y u v) : ArmEdge s x y v u := by
  unfold ArmEdge GateEdge at *
  tauto

omit [Fintype V] [DecidableEq V] [DecidableEq F] in
private theorem coupled_even {p : List V} (h : Coupled s.A p) :
    ∃ d : ℕ, p.length = 2*d := by
  induction h with
  | nil => exact ⟨0,rfl⟩
  | cons _ _ ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨d+1,by simp [hd,Nat.mul_add]⟩

omit [DecidableEq V] [Fintype V] in
private theorem unique_left {p q a b : List V} {z : V}
    (nd : (p ++ z :: a).Nodup) (eq : p ++ z :: a = q ++ z :: b) :
    p = q := by
  have miss : z ∉ p := fun m => (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
  rw [eq] at nd
  have miss' : z ∉ q := fun m => (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
  rcases List.append_eq_append_iff.mp eq with ⟨l,rfl,h⟩|⟨l,rfl,h⟩
  · cases l with
    | nil => simp
    | cons w l => exact (miss' (List.mem_append_right _ (List.mem_cons.mpr (.inl (List.cons.inj h).1)))).elim
  · cases l with
    | nil => simp
    | cons w l => exact (miss (List.mem_append_right _ (List.mem_cons.mpr (.inl (List.cons.inj h).1)))).elim

theorem OuterHit.armEdge (a : c.OuterHit s k x y) (w : Wired s)
    (side : z = x ∨ z = y) {p q : List V} (even : Coupled s.A p)
    (eq : s.path z = p ++ u :: v :: q) : ArmEdge s x y u v := by
  have l : s.labeled z = true := side.elim (fun e => e ▸ a.lx) (fun e => e ▸ a.ly)
  have hu : u ∈ s.path z := eq.symm ▸ List.mem_append_right _ List.mem_cons_self
  have hv : v ∈ s.path z := eq.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have via := a.entry.path z l
  have nd := a.forest.simple z l
  have chain := (a.forest.walks.path _ l).chain
  rw [eq] at nd chain
  have lu : s.labeled u = true := by
    by_contra! fail
    have pend : Pending s u :=
      ⟨(a.forest.tracked.table.paths z u hu).resolve_right fail,Bool.eq_false_iff.mpr fail⟩
    obtain ⟨b,eb⟩ := via _ pend hu
    have e := unique_left nd (eq.symm.trans eb)
    obtain ⟨r,hr⟩ := coupled_even even
    obtain ⟨d,hd,h⟩ := w (s.parent u) (a.core.ord.pred _ pend.1)
    obtain ⟨m,hm⟩ := coupled_even h
    rw [e,hd,List.length_append,List.length_singleton] at hr
    omega
  cases lv : s.labeled v with
  | false =>
    have pend : Pending s v :=
      ⟨(a.forest.tracked.table.paths z v hv).resolve_right (by simp [lv]),lv⟩
    obtain ⟨b,eb⟩ := via _ pend hv
    have ee : p ++ [u] ++ v :: q = s.path z := by simp [eq]
    have e := unique_left (ee.symm ▸ a.forest.simple z l) (ee.trans eb)
    obtain ⟨d,hd⟩ := a.forest.walks.ends _ (a.core.ord.pred _ pend.1)
    have par := List.singleton_inj.mp (List.append_inj_right' (e.trans hd) (by rfl))
    exact .inl (.inr (.inr (.inl ⟨side.elim (fun f => .inl (f ▸ hv))
      (fun f => .inr (f ▸ hv)),pend,par.symm⟩)))
  | true =>
    have wc : (u :: v :: q).IsChain (Link s) := chain.right_of_append
    have h := (List.isChain_cons_cons.mp wc).1
    have known := a.orig.tail a.core wc (List.nodup_append.mp nd).2.1 _ List.mem_cons_self
    have same := h.resolve_right fun f => Bool.noConfusion (lv.symm.trans (a.orig.name _ known f.1))
    exact .inr (.inl ⟨same,lu,lv,z,side,p,q,even,eq⟩)

end UMP.HI.Config

namespace UMP.HI.Config
variable {V F : Type} [Field F] {A B : V → V → F} {p : List V}

theorem Coupled.at_pairs (m : Coupled A p)
    (ok : ∀ u v q r, p = q ++ u :: v :: r → Coupled A q → Adj A u v → Adj B u v) :
    Coupled B p := by
  induction m with
  | nil => exact .nil
  | cons h _ ih =>
    refine .cons (ok _ _ [] _ rfl .nil h) (ih ?_)
    intro u v q r e a b
    exact ok u v (_ :: _ :: q) r (by simpa using e) (.cons h a) b

end UMP.HI.Config
