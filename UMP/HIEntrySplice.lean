import UMP.HIEntry

/-!
# Synchronized splicing of a path and its parent prefix

If the parent path meets the region, both paths get the same splice.
If it misses and the next vertex is outside, any splice must be
strictly later than that next vertex.
-/

namespace UMP.HI.Config
variable {V F : Type} {s : State V F} {d : Step2 V} {c : Config V}
  {x z u : V} {a b q p : List V}

theorem splice_later (eq : a ++ q = p ++ z :: b)
    (hit : ∃ y l, q = y :: l ∧ d.inside y = true)
    (miss : p.any d.inside ≠ true) (out : d.inside z = false) :
    ∃ l, Path.splice a d.bud d.tip q = p ++ z :: l := by
  obtain ⟨y,l,rfl,hy⟩ := hit
  rcases List.append_eq_append_iff.mp eq with ⟨t,e,h⟩|⟨t,e,h⟩
  · cases t with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at h
      exact Bool.noConfusion (hy.symm.trans (h.1.symm ▸ out))
    | cons w t =>
      have f := (List.cons.inj h).1
      apply False.elim
      apply miss
      rw [e]
      exact List.any_eq_true.mpr ⟨y,List.mem_append_right _ (List.mem_cons.mpr (.inl f)),hy⟩
  · cases t with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at h
      exact Bool.noConfusion (hy.symm.trans (h.1 ▸ out))
    | cons w t =>
      have f := (List.cons.inj h).1
      subst w
      exact ⟨t ++ [d.bud,d.tip] ++ y :: l,by simp [Path.splice,e]⟩

variable [DecidableEq V]

theorem Splice.sync (m : c.Splice s d)
    (first : ∀ v, s.labeled v = true → (s.path v).any d.inside = true →
      ∃ y l, suffix (s.path v) d.c = y :: l ∧ d.inside y = true)
    (lx : s.labeled x = true) (lu : s.labeled u = true)
    (out : d.inside z = false) (e : s.path x = s.path u ++ z :: b) :
    ∃ l, s.liftPath d x = s.liftPath d u ++ z :: l := by
  simp only [State.liftPath,ite_eq_right (m.fresh x lx).2,ite_eq_right (m.fresh u lu).2]
  by_cases hu : (s.path u).any d.inside = true
  · have hx : (s.path x).any d.inside = true := by rw [e,List.any_append,hu]; rfl
    rw [ite_eq_left hu,ite_eq_left hx]
    have h := (m.meet x lx hx).symm.trans e
    conv_rhs at h => rw [m.meet u lu hu,List.append_assoc]
    have tail := List.append_cancel_left h
    exact ⟨b,by simp [Path.splice,tail]⟩
  · rw [ite_eq_right hu]
    split
    · next hx =>
      exact splice_later ((m.meet _ lx hx).symm.trans e) (first _ lx hx) hu out
    · exact ⟨b,e⟩

theorem Gate.first {mask : V → Bool} (gate : Gate s mask d.c) (m : c.Splice s d)
    (old : ∀ v, s.labeled v = true → ∀ z ∈ s.path v, d.inside z = mask z)
    (f : Forest s) (v : V) (lv : s.labeled v = true) (hit : (s.path v).any d.inside = true) :
    ∃ y l, suffix (s.path v) d.c = y :: l ∧ d.inside y = true := by
  have a := f.walks.track lv
  have nd := f.simple _ lv
  have mem : ∃ z ∈ s.path v, mask z = true := by
    obtain ⟨z,h,e⟩ := List.any_eq_true.mp hit
    exact ⟨z,h,(old v lv _ h).symm.trans e⟩
  rw [m.meet v lv hit] at a nd mem
  obtain ⟨y,l,h,e⟩ := (gate.tail (f.walks.track m.anchor) a nd mem).2.2.1
  have hy : y ∈ suffix (s.path v) d.c := by rw [h]; exact List.mem_cons_self
  exact ⟨y,l,h,(old v lv y (tail_sub hy)).trans e⟩

theorem Forest.gate {f : Fork V} {y : V} (p : Forest s) (lx : s.labeled x = true)
    (ly : s.labeled y = true) (found : s.fork x y = some f) (same : f.left = f.right)
    (known : ∀ z, f.inside s z = true → s.known z = true) :
    Gate s (f.inside s) f.left := by
  refine ⟨State.fork_away found (p.simple _ lx) (p.simple _ ly) same,?_,?_⟩
  · intro z hz
    exact Bool.eq_false_iff.mpr fun e => Bool.noConfusion (hz.symm.trans (known z e))
  · intro u v e out inside
    have h := p.walks.cross p.simple found lx ly e out inside
    exact (h.2.2.resolve_right (fun a => a.2 same)).1

end UMP.HI.Config
