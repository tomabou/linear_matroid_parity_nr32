import UMP.HIDirtyTrace

/-!
# The alternating edges carried by the paths of the HI search

Pair consecutive entries from the beginning. The exposed endpoint of
an odd path is the last vertex. A turn at a pending upper vertex
reverses whole pairs because the path up to its parent is odd.
-/

namespace UMP.HI.Config
variable {V F : Type} [Field F] {A B : V → V → F}
  {p q a b : List V} {x y z u v : V}

inductive Coupled (A : V → V → F) : List V → Prop
  | nil : Coupled A []
  | cons {u v : V} {p : List V} : Adj A u v → Coupled A p → Coupled A (u :: v :: p)

def OpenRoute (A : V → V → F) (p : List V) (x : V) :=
  ∃ q, p = q ++ [x] ∧ Coupled A q

def Wired (s : State V F) : Prop :=
  ∀ x, s.labeled x = true → OpenRoute s.A (s.path x) x

theorem Coupled.append (h : Coupled A p) (t : Coupled A q) : Coupled A (p ++ q) := by
  induction h with
  | nil => exact t
  | cons e _ ih => exact .cons e ih

theorem Coupled.rev (h : Coupled A p) : Coupled A p.reverse := by
  induction h with
  | nil => exact .nil
  | cons e _ ih =>
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    exact ih.append (.cons e.symm .nil)

theorem Coupled.strip (h : Coupled A p) (t : Coupled A (p ++ q)) : Coupled A q := by
  induction h with
  | nil => exact t
  | cons _ _ ih => cases t with | cons _ ht => exact ih ht

theorem Coupled.mono (h : Coupled A p)
    (f : ∀ u ∈ p, ∀ v ∈ p, Adj A u v → Adj B u v) : Coupled B p := by
  induction h with
  | nil => exact .nil
  | cons e _ ih =>
    exact .cons (f _ (by simp) _ (by simp) e)
      (ih fun u hu v hv => f u (by simp [hu]) v (by simp [hv]))

theorem OpenRoute.mono (h : OpenRoute A p x)
    (f : ∀ u ∈ p, ∀ v ∈ p, Adj A u v → Adj B u v) : OpenRoute B p x := by
  obtain ⟨q,rfl,t⟩ := h
  exact ⟨q,rfl,t.mono fun u hu v hv => f u (List.mem_append_left _ hu)
    v (List.mem_append_left _ hv)⟩

theorem OpenRoute.finish (h : OpenRoute A p x) (e : Adj A x y) :
    Coupled A (p ++ [y]) := by
  obtain ⟨q,rfl,t⟩ := h
  rw [List.append_assoc]
  exact t.append (.cons e .nil)

theorem OpenRoute.grow (h : OpenRoute A p x) (e : Adj A x y) :
    OpenRoute A (p ++ [y,z]) z :=
  ⟨_,(List.append_assoc _ [y] [z]).symm,h.finish e⟩

theorem OpenRoute.close (h : OpenRoute A p x) (r : OpenRoute A q y) (e : Adj A x y) :
    Coupled A (p ++ q.reverse) := by
  obtain ⟨q,rfl,t⟩ := r
  rw [List.reverse_append,List.reverse_singleton,← List.append_assoc]
  exact (h.finish e).append t.rev

theorem OpenRoute.split (h : OpenRoute A (p ++ z :: b) x)
    (r : OpenRoute A p u) :
    Adj A u z ∧ OpenRoute A b x := by
  obtain ⟨a,eq,t⟩ := h
  obtain ⟨q,rfl,hq⟩ := r
  cases b with
  | nil =>
    have ex := List.singleton_inj.mp (List.append_inj_right' eq (by rfl))
    subst x
    have ea := List.append_cancel_right eq
    subst a
    cases hq.strip t
  | cons v b =>
    have aux : ∃ l w, v :: b = l ++ [w] := ⟨_,_,(List.dropLast_append_getLast (List.cons_ne_nil v b)).symm⟩
    obtain ⟨l,w,ew⟩ := aux
    rw [ew,← List.cons_append,← List.append_assoc] at eq
    have ex := List.singleton_inj.mp (List.append_inj_right' eq (by rfl))
    subst w
    have ea := List.append_cancel_right eq
    subst a
    rw [List.append_assoc] at t
    cases hq.strip t with
    | cons e hl => exact ⟨e,⟨l,ew,hl⟩⟩

theorem OpenRoute.turn [DecidableEq V] (h : OpenRoute A q y) (r : OpenRoute A b x)
    (miss : z ∉ p) (e : Adj A y x) :
    OpenRoute A (Path.upper q (p ++ z :: b) z) z := by
  rw [Path.upper_eq miss]
  exact ⟨_,rfl,h.close r e⟩

end UMP.HI.Config
